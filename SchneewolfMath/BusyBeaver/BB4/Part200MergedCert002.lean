import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1814M : Machine 4 := unpackMachine4 2051159237
noncomputable def c1814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cc003c403ccc0f30c3ccf003000cc000c300300003300cc
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f2ccff4f3fd303c7c0f10cff7f3fd
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1814tll c1814tlr
noncomputable def c1814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3ccfc8f3f2fcfc8cff3
noncomputable def c1814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3c33ff0cf03f3fcfcf
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1814t⟩
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tll.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlr.values = true := by
  decide +kernel
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trl.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trr.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 2051159477
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c803f2ccff7f3fd0c0c800f1c03c7003c000c0003cf00f033fd
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c00cfc033fc0cff3fccfff3f0fc80ff3c3fcffff3
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 2051159537
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c03f203fcc00f1000c0f0f0f00f033fd
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 2051159577
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd0fff7cffc03ff0cffc003c403fc30ff0c0fc000c3c03cf03f3c3fc
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf3ff3cf3cf3c33c33cf03f3c3ff23ffc8f3f200fc833f203fc80ff3
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 4662359217
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33fc03e03fcc33fd000c0f0f0003c403f2
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 8451159257
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c73f13c3303100c03303033331
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3c3f333c83f23fcbc0f
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 8451159337
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fc83f3fc3c0f133f4c0c00c000c3c30ffd
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 8451159397
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fcc00ffc3ccfd3ff4f0c00c0c0c03c43f2
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 8451159437
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0fccffd0fcbc0f03c4c3c3cf3cf000c3c30ffc0cfd
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8451159477
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8cfd3ff7c320cf0f3c00c033030f00f1
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0f0fc8ff2ffcbf0f
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 8451159537
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fccffd0fcbc0f0fc40fc03c4c3c00c03f03cf0cfd
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 8451159557
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f0fccc0f3c3cffd03f4cfd3cf003000f0c3c03c43f2
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 8451159597
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcffc3c3f3f03c0cf3ff40f133f4c3c00c03303cf03f2
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 11046359217
noncomputable def c1827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0fccc3e3cfbc0f3ff40f133f7cf000c3c30ffc03f2
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  decide +kernel
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 12310359217
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce33f4ffd0fc8f3100c033030c40f1
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 12342359217
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc4cfd3ff4f3100c03f030c40f1
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 14851159337
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f3f0fff3f3ff7ffd03c4cfdf3f43f2
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 14851159397
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7fcc03c4cfdffc3c0c00c3c30f3c3ccc
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ffff43f20fcfc3f
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 14851159437
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fccffd0fcbc3f33f7ffc03c7c3c00c3c30f3f3cfd
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 14851159477
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff00fc80ff33c3fc33fd000c3f03c003c7f032
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 14851159537
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fcffd0fc4cfdf3f43f2
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 14851159557
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffdfff43f333f7ffc03c7c3c00c3c30f3f3cfd
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 14851159597
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fc83f333ffcfd03c4cfdf3f0030f0c3c3cfff0ffd
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 17446359217
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc0ff300fcbf03efc0fff0fd0cff400f1000c3f0303c3f7f032
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 21251159237
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fd0cff400f1c03c733fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcfff30ffcf3ff3fffcf0ff333fcfc3f2c0fc8c3f203fcfcff3
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 21251159297
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03c43f133f4ccc0f303f000c0cf03fc0fcc
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ff0fcf03ff0fccff
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 21251159337
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f0fc83f3fcfc0f133f4ccc00c030c3f30ffd
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 21251159397
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fc3f20fcc33f33f40f10fc4ccc00c00f03f30ffd
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 21251159437
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f2f3f4ffd0fcc0f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 21251159497
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f20fcfc3f03c4cfd00c0cfc3ff0ffd
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 21251159537
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fccffd0fcbc3f0fc4ffc03c4cfc00c03f00ff0cfd
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 21251159557
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fc83f333fc3fd0fc4cfd3ff003033f03fc03c4ffd
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 21251159597
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fc3f20fcfcff33f40f10fc4cfc00c03f03ff0ffd
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 22531159217
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fcffd00c00f133f43f2
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 25091159217
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fcccfd00c00f13ff7c3f
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 806375277
noncomputable def c1849tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0303ff0cffc333f0000c330300cfc00ff0
noncomputable def c1849tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc73fcc003c40fcccc33033ccccf303fcc
noncomputable def c1849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1849tll c1849tlr
noncomputable def c1849trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8c03200fc8cffd303f433fd03ff43ffd
noncomputable def c1849trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc30f3cc3cc0ffe303f803fe30ff8cffe
noncomputable def c1849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1849trl c1849trr
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1849t⟩
theorem c1849tll_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tll.values = true := by
  decide +kernel
theorem c1849tlr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tlr.values = true := by
  decide +kernel
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1849tll c1849tlr (by decide +kernel) c1849tll_closed c1849tlr_closed
theorem c1849trl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trl.values = true := by
  decide +kernel
theorem c1849trr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trr.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1849trl c1849trr (by decide +kernel) c1849trl_closed c1849trr_closed
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 2051175297
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00fc80ff30003c00f1000c000cc03f3033fd
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 14851175297
noncomputable def c1851tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b9601e5b0170580796c00000d2d6c9016980796b805a796e5ae01698f2d71405a6dcb5c517058000180000000006026e5800018005a6000dc500000cb5b24
noncomputable def c1851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x120196a74004e5a5a9d5c16dcb619000000032810000dcb4a066e58f2d8645c163cb61926e580038645c1796e5b0000065b96d85c16000e1926e5b72d864
noncomputable def c1851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2673052718784) c1851tll c1851tlr
noncomputable def c1851trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e0800065a538282e0dcb72b400b0f2dccd002cdcb73360b80f2dcadb4dcdcb72b6d370f2dcad72e0000f2b60b80003cad72e03cb72b5cb8372dcad
noncomputable def c1851trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c019675c00b65a59d7b4dd96e56ddcb865b95b782e196e56ded3700795b772e001e56ddcb8000058f0000d29d20ed37000058f82e0000163e0b800795b7
noncomputable def c1851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13268099) c1851trl c1851trr
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107140418733) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7201e5b968f2dcb4a01940018000), (unpackWindows 8 3 5 0x2c0b4e0b83970b4dcb82e6e58000), c1851t⟩
theorem c1851tll_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tll.values = true := by
  decide +kernel
theorem c1851tlr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tlr.values = true := by
  decide +kernel
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2673052718784) c1851tll c1851tlr (by decide +kernel) c1851tll_closed c1851tlr_closed
theorem c1851trl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trl.values = true := by
  decide +kernel
theorem c1851trr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trr.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13268099) c1851trl c1851trr (by decide +kernel) c1851trl_closed c1851trr_closed
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107140418733) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 771175437
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83f3f3f40f133f4ffd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 774375477
noncomputable def c1853tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc0fff00ffcc3ff0cffcc03f0c0fc000c0c030003f3c0fc
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff433fdccff4f3fdc03c430f13fff3fffc003c730f1
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1853tll c1853tlr
noncomputable def c1853trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b03ce30f3bc3ce0c03b300ec0fc8c3f2f0fc803ce
noncomputable def c1853trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1853trl c1853trr
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1853t⟩
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tll.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlr.values = true := by
  decide +kernel
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853trl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trl.values = true := by
  decide +kernel
theorem c1853trr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trr.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1853trl c1853trr (by decide +kernel) c1853trl_closed c1853trr_closed
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 777575477
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40f10fc4ff000c0cf00fc03fc
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f38ffd33f43fdcff43f2
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 3331175497
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40f10fc4ff000c0cf00fc03fc
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cffd33f43fdcff43f2
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 774391437
noncomputable def c1856tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f000fcc03f0c0fc0c0f3303c000c0f030fc0c0f03c
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0c3f730fd3c3f400f100ff303fc30ff300f1
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1856tll c1856tlr
noncomputable def c1856trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cec0f38c3ce0cf38c3f23cff403f2c0fc803ce
noncomputable def c1856trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3fcccff30ffcf3fcec3f38cfce0ff380ff3
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1856t⟩
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tll.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlr.values = true := by
  decide +kernel
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trl.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trr.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 806391237
noncomputable def c1857tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c0cc000c3000c3033033cc
noncomputable def c1857tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8f3fdc03c433fdccff7f3fd
noncomputable def c1857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1857tll c1857tlr
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcffffecfff8fffef3ff80ffec3ff8cffe0fff80ff3
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1857t⟩
theorem c1857tll_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tll.values = true := by
  decide +kernel
theorem c1857tlr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tlr.values = true := by
  decide +kernel
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1857tll c1857tlr (by decide +kernel) c1857tll_closed c1857tlr_closed
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 806391277
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032f00c8f03dfc0f433fdfc03033cc000c3300c3c03000f1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f303fcc30f3cc3ccf0f33c3fbf0fe303f830fecc3f80ffe
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 806391437
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff83f2f3f4ffd0ff80f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 14851199237
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cfdff333cc3f300f1f3330cc333300c00c000c03303cc
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcff3ffcf3ff0fccff2ffc83f23ff7ffdcfcb3f3
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 838247237
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2f033000f1000c3000c3033300f1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 838255257
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2003c700f1000c0c0ccf0333000d
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 838263257
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00370031003c700f130333c0cc000c0c00cf00300031
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33bc3f20c33b30ce00fcb03f2c03c8c0f2f03c8c3f2
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3fcf3803f30cf3b33ce3cf3b03f3
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 838271257
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1f033000f1c03c700cc000c0c03000330c0cc
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c3f2f0fc803f200037000d000cb03f2
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf3cefcf3833cec0f38c3cef0f3b33ce
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 838295257
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff3c003403f200f3800f10c3c400cc000c0c03030330000d
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 838311257
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc0ff300fc8f00e0cf38f0f1c0034c0cc000c3c030003c4c032
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 838343257
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c40031c00c43031f0030c0cc000c0000c30033c0cc
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ce0c338c3f2f0fc800cef03c803f2003cb00f2303cb03f2
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f30cfcc03f3c0fccc3f3ccf38f3ce3c33bf0ce0cf3bf3ce
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cfcff3f303fcfcff3
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 838375257
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc40ff133f30c3cc03f3000f1303300ff033fc003f0000c0c0f030fc003cc
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03fcc33ce00fc80ff203f3b03fd03ff700fdc00f400fd00ff70ffd
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 838391257
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcc33ce3c33bf0ce0cfcfc0f2c00f4c0f2c00c40030f0030c0cc003c403f2
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 838399257
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1f033000f1c03c700cc000c0c03000330c0cc
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cef0fc8300ecc03b03f2000f7003d00fc8c3f2
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3fcf3800f3c03cf33ce30f3bc3ce0cf38f3ce
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 838247277
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000e0cf3b03f230fcbc3f2003c700f1000c0c0ccf033003f2
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 8518247297
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f00f3833ce03fcc00f10c3c400cc000c0c0303033003f2
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 9798247297
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x12396a42a310000c900a01123800a2a313d2a6b87d146b1839c6d0c7cea6b87d1400000030a015f0039c6ca436896a43c546cc0003405c1238c901814000000006004e38000060012380031814368800a3c54672000a78ac
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x186d21544660025215323a186c515446600248051c1e6c9c0001c1e00241851c1e0024515323a00001850e023c4c0000e02784c0000e023cbe6b88b01368839c52796cc000a5681672039c86f17cd66b88b1900008050e02
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7463579627065) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x6080000140f000028712031c30000140f80cc52b913e8ccce439b227cd4e438d368ccc52b913e94f9c4574d68cd852b9ec274f9c4574d64479c4594be80d8197609e8cd8197609e3cbce2980b680d852b9ec280cce439b22
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x94fa1cd6ae36b195cf66db74fa1cd6ae36b1a1cd70cf44794ad5e935f021cd70cf5f015cf66db80d80074e7390f0007384f1c314ad486f1c30a9936434478000262b90f0000262b4478007384f8cd80074e73
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 177807399) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1678496062090) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 7 0x8734e439ae14ad14ace295a9039c2a652151454c9000280072014185000c000), (unpackWindows 23 2 7 0xf4a6721ac65f0253e74fa43c7cea33680d9f358cce0336cc0f2f6c9cda2447861b123870c0024000), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7463579627065) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 177807399) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1678496062090) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 21318247297
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc40ff133f30c3cc03f3000f1303300ff033fc003f0000c0c0f030fc003cc
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ff003ff00ffc0ffc3fce03fcc33ce00fc80ff203f3b003f
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 22598247297
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8c3f103fc4cff133f3000f1000c0c0cc30f30c0f1
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc0ffc0fff0ff380ff303fc83ff20cf3b003f
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 838255337
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03373cc03c43f2cc3300c0c30f3000c0c3000330cc
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 838263337
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331c3333cc00c700c00c0c303cc330c
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce3f380cd0fc400d0c340f2
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 838271337
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc0fc300ccc30f3000c0c300cc00f0
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c38cce3f383f203c43f1033400e
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 838295337
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc80f10334ccec33300ccc3033000c0c303cc33cc
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 838303337
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03c80f103343f2cf3330cc330f3000c0c30c030331
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 838311337
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc0f3330ccfc300c03333303cc0c3000c30300cc30f0
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3ce3c38cce3f383320fc8ff103c4cf10334c0e
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 838335337
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f380fdcf300f10fc8f0c303330c003003030c0f30c0330cc
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 838343337
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f31c3333ccf0c700c00c0c303cc330c
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce3f38f3df3c7ff130f40fd
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 838351337
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cccfc300ccc333303cc0c3000c30300cc30f0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f33c38cce0f380fd0fc8cf1cf300f13fc4c0e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 838375337
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03f40f10fc43f2c33300ccc30f3000c0c300fc33cc
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 838383337
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83f103f4ccecf3330cc330f3000c0c30c0300f1
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 838391337
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fcc3f203c40fd333b30cc330f3000c0c30c0333cc
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 838399337
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fcc3f203c40fd333b30cc330f3000c0c30c0333cc
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 838247357
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70cccf3030c00c000cc03330c
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383f23cc40f103c80ce
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 8518247377
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf3338f320fc8fce03c70cccf3300c00c0330cc30c32
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 9798247377
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f383f30fc8f3203c8cce03c73cc0cc730c00c300cc330c32
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 21318247377
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f383f30fc8c323cc8cce03c70cccf3300c00c03f0cc303f1
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 22598247377
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff3338f320fc8fce0fc73cc03c730c00c300cc330c32
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 8518247397
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3203c4c32f0cb30cc33300c00c03300c333cc
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf330fcc0cf3f380330fcbff23338c33
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 21318247397
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c80f10fc7c32c3303cc00c03f0c0333cc
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf330fcccff3f38c333fcbff23338333
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 838255437
noncomputable def c1896tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3003c300f0f030000c03030cc0c0003c
noncomputable def c1896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c0cdf033400cdf03f000f1c03c700cd
noncomputable def c1896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1896tll c1896tlr
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3ceccf38f3cef0fc803f2c0fc8c3f20cf380ff3
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1896t⟩
theorem c1896tll_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tll.values = true := by
  decide +kernel
theorem c1896tlr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tlr.values = true := by
  decide +kernel
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1896tll c1896tlr (by decide +kernel) c1896tll_closed c1896tlr_closed
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 838263437
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1f03f00031c00c7c03ccc0f0f030000c33030300f0c0fc
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc8c3f2303cbc0f200fcb30cd003cbc0cd30034c0cd0c33700f2
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f3fcf3803f3c0fcc33ceccf38f0ce0c33b30cefc338f3ce
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3ccfccf3f3fcfcccff3
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 838295437
noncomputable def c1898tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f300fcc33f3000cc03330000c0f030fc0c33330
noncomputable def c1898tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ff3c033f0ccfc33cf03c3c3f0f00f3c0fcf0
noncomputable def c1898tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c1898tlll c1898tllr
noncomputable def c1898tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c3c0f3f03c00cf3fff00ffc33ff03ffc3303c
noncomputable def c1898tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c0fcf33f3c3fcf00f3ccccf0f33cfccf0cf3c
noncomputable def c1898tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1898tlrl c1898tlrr
noncomputable def c1898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1898tll c1898tlr
noncomputable def c1898trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fc3f3f3fcfc30ff0ccfccc3f0f0fcfc3f33cfc
noncomputable def c1898trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd003c40cf10c334fffcfcff0cffccfff3fffc
noncomputable def c1898trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1898trll c1898trlr
noncomputable def c1898trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3403cdfc3340ccd33334c3cd
noncomputable def c1898trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc833ce0ff38ffcd33f343fcdcff37ffcd
noncomputable def c1898trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1898trrl c1898trrr
noncomputable def c1898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1898trl c1898trr
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c1898t⟩
theorem c1898tlll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlll.values = true := by
  decide +kernel
theorem c1898tllr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tllr.values = true := by
  decide +kernel
theorem c1898tll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c1898tlll c1898tllr (by decide +kernel) c1898tlll_closed c1898tllr_closed
theorem c1898tlrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrl.values = true := by
  decide +kernel
theorem c1898tlrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrr.values = true := by
  decide +kernel
theorem c1898tlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1898tlrl c1898tlrr (by decide +kernel) c1898tlrl_closed c1898tlrr_closed
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1898tll c1898tlr (by decide +kernel) c1898tll_closed c1898tlr_closed
theorem c1898trll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trll.values = true := by
  decide +kernel
theorem c1898trlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trlr.values = true := by
  decide +kernel
theorem c1898trl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1898trll c1898trlr (by decide +kernel) c1898trll_closed c1898trlr_closed
theorem c1898trrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrl.values = true := by
  decide +kernel
theorem c1898trrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrr.values = true := by
  decide +kernel
theorem c1898trr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1898trrl c1898trrr (by decide +kernel) c1898trrl_closed c1898trrr_closed
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1898trl c1898trr (by decide +kernel) c1898trl_closed c1898trr_closed
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 838303437
noncomputable def c1899tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x167b2318b04c9e36462c01678d918b04c9ec8c62c00990003794000000006024f580001804c9e0001630167806c8b0
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c9e000d8b400b462c7d40000000ca0400b322c7d4059f18c62c000b0d8c7d40264c8b1f50099462c7d4
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316346861744) c1899tll c1899tlr
noncomputable def c1899trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8b2b640048d8cac9001318b2b24099463163d002c36458f4099323163d002cc8c58f400b463163d
noncomputable def c1899trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca9d20c0004595b260000329d20c004c59591e00000194e080004595382001201964780003195b26
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73583321) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41071068733) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11656318b2311b2318b19160d8c00d801940018000), (unpackWindows 5 3 5 0x160264993c0048000), c1899t⟩
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tll.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlr.values = true := by
  decide +kernel
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316346861744) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trl.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trr.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73583321) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41071068733) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 838335437
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff300fc833ce3c3f430fdcc3f7f0fd303f0f03cfc0f3f030000c0f030cc0f000f1
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 838343437
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1cc0f4c0fc3c0c7f031300f3c03c000c330303c0c3303c
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf30ce3c33833cecc3f403f2303f7c0fd0c3f430ce
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 838351437
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf380ff33c03b30fd00fc833ce3c3c4c0fc003c4f030000c3c030cc0f030fd
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 838375437
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f003fc0c3f330fc3c3f0f03cfc0f3f030000c0f030cc0f0c0fc
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff33c3f7f0fd00fc800f10c3f4f3fc0cff333fcfcff330fd
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1904M : Machine 4 := unpackMachine4 838383437
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7c6201b62d24f8806d8b4b3e201b62d1327806d8b47c62000e2d231880038b4059e01b62d24f880038b48c62000163009900037944c9e0001630000000018093d6000060231580001807c620001632cf880038b4
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2cd6b5f5000b0dad7d40264d6b5f52318b5ad8b4b3e2d6b62d1f18b5ad8b4026436b5f50167b5ad8b48c6236b62d1327b5ad8b4b3e236b62d13278dad8b4059e36b62d24f88dad8b47c6236b62d24f8b5ad8b4
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758803124) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c6236b5b16cf88dad6c57c6236b5b141678dad6c58c6201b5b153278dad6c593e236b5b16cf8806d6c5002cd6b5af64f8806d6c5026401b5af532780036ad7c62000dab631880036ad0264d6b5af5f18806d6c5
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36a74830000d6d6c980000ca74830012019647800000653820000d6d4e08004b5b591e0012d6b6b26318b5ad6c5001236b6b26cf8b5ad6c5059ed6b5b164f8b5ad6c57c62d6b5b1400035adad9
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316329543365) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd6d5ad68dad00da01940018000), (unpackWindows 10 3 5 0xb01328c62f8c6cf8c9f1059e993c0048000), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758803124) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316329543365) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 838391437
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb30fdc03c430fd00fcbc0fcc03f0c0fccc0f000303c0c0303c003f000f1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 838255457
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb300dcc3c4300d00fcb00f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 838271457
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cc0ff3ccf38f00e0cf3830f3300c8f0f1cc034c0fc000c3c030003c403f2
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 838295457
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb300d003c700f100fc83031303f3c0fc300f00030000f3003cf00f33031
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc0cec0338c0ce0cf380ff3
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 838303457
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce03fcf300d00fc800ce0c0c400f1000c0003c303f0c00d
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 838335457
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30313c0f0c0fcf03f3003c000c0f030000f3c03c
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2cc3f403f2c0fcb303dfc0c400f1c03c430fd
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cefc33833ceccf3bc0ce0033b00ce30338f0ce
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 838343457
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c7c0fc0c0c4c03c000c0003cc00f0c0fc
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c3f2f0fc803f2003c700f1cc0f703f2
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1911tll c1911tlr
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3ceccf38f3cecc338c0cef033830ce0cf380ff3
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 838375457
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fc833ce003c40030303f3303d
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 838383457
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f730fdcc0f40ff10ffc4c0fd003c40ffc33ff003fc000c0c0fc30ff033f1
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03fcc33ce00fc80ff203f38cffd0fff733fd30ff433fd03ff73ffd
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 838391457
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc800cec0fcb303d00fc8c3f2003c7c0fc0c0c7003c000c0003c303f300f1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff30ffcccff3f3fcf3ff303fccf3cefcf3833ce3033bc0ceccf3b0ff3
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 838247477
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03bc3f20c03b03f2cc3c403f230fcb00f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 8518247497
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f13c3c4f03200cf0c33c000c3c030300f0c0fc
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf03fcf300f0c33c30f30cf3b33cecc0cf30f3
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 21318247497
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3303f0cf380ff3003c40030303f003f2
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 838255537
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f383cd03c43f10fc83fc03f30fc3fc003033c03f0c0f33fc
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 838263537
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f380f203343cd0fc80f1cff0031c0f003033c0ff0c3f000d
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 838271537
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fc0fc0ff000c00f033c003c
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333383ce3f383f203c43f10f340ce
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 838295537
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc80f10f34ccec3f303cccf0cf000c03303fc33fc
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 838303537
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03c80f10f343f2cff333cc3f0ff000c0cf0c0f0331
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 838311537
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f303cccf30fccfc0cf00fc333000c3030c3c0ff0
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3ce3c38cce3f383320fc8ff133c43f10f34c0e
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 838335537
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff30fc33f0ff000c0cf00fc303c
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383fd3ff00f10fc43f2
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 838343537
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fccff3c313fc3ff000c0cf0f3c303c
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccef338fce3ff7ffd33f7cfd0ff43f2
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 838351537
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff43f2333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 838375537
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83f10ff4ccecff303cc3f03f000c0cf03fc00f1
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 838383537
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fcc3f20fc43fd333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 838391537
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff43f2333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 838399537
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff43f2333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 838247557
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f38fce0fc83f13fc4cce03c43fccff00fc00c303cc3f0cf1
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 8518247577
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf33383f23fc8fce03c70fccff303c00c0330ccf0cf2
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 9798247577
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f383f33fc8cf20fc8cce03c73fc0cc733c00c303cc3f00f2
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 21318247577
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff33383f23fc8fce0fc73fc03c703c00c03f0c3f0cf2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 22598247577
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffccce0fc8ff23f380f10fc70fc00c303ccff0cf2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 838247597
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fcb3fc03c4cf103f30fc00c3030c0f03fc
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff33f3bfce333bcce0f38cf3
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 841455237
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2c03c4c0cd000c3000c003c7c0cd
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 841455337
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff33033403f200f3800f10c3c4000c000c0c030c003000cd
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 841455437
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcbc0cdc0334c0cd00fc800f1c03c4003c000c03030c00f000cd
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3ce0cf3b33cefcf38cff3
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 841455457
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20033b03f2f033403f230fcb00f1000343031000c3003c003c4c0cd
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3ce0cf3b33cefcf38cff3
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 841455537
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff000f1c0ff300fc00ff00ffcc00f00ff033fc003f0000c0c0f030fc000fc
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03fcc33ce00fc80ff203f38c3cd03f34c0cd03fc43ff100f34cfcd
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 841463217
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334c00df0034c0cd003c700f1000c00031c00c7000d
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33bc3f20c33b30ce00fcb03f2c03c8c0f2f03c8c3f2
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3fcf3803f30cf3b33ce3cf3b03f3
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 8521471217
noncomputable def c1943tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x192896faac88c985beab2000896faac84ca25beab2132616faac8000000006000003efa18000125beab2192616faac8
noncomputable def c1943tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ca2fbeab21328befaac864a2fbeab223263efaac80012fbeab213263efaac86498fbeab20008befaac8
noncomputable def c1943tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416077417160) c1943tllll c1943tlllr
noncomputable def c1943tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17d57094099000361502657d0d8564c9000061594640000a04000000328100017d0ca065190000615
noncomputable def c1943tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93257d571140005f55c4502657d571164c95f5563d93257d55ec41195f557b194657d55ec65195f5563d
noncomputable def c1943tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41170589617) c1943tllrl c1943tllrr
noncomputable def c1943tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526782947969) c1943tlll c1943tllr
noncomputable def c1943tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251900b7675061557dfba658555f7ee9046402dd9d658500b7ee994657d571164c500b7ee9061402dfba64c555f7ee9
noncomputable def c1943tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c98fbe9439326000050e4c985be94380000065382946557dd9d592600003828c980000e080006865382
noncomputable def c1943tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75520505461) c1943tlrll c1943tlrlr
noncomputable def c1943tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64985bf6eaa3260005baa4c985bf6ea93260005baa8ca20002478004806591e0013a1964799260005baa
noncomputable def c1943tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x30fbf6ea99263efdbaa8c98fbf6eaa32c16fdbaa00305bf6ea932c16fdbaa64b05bf6ea93263efdbaa
noncomputable def c1943tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415406341034) c1943tlrrl c1943tlrrr
noncomputable def c1943tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728858556702) c1943tlrl c1943tlrr
noncomputable def c1943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75530329157) c1943tll c1943tlr
noncomputable def c1943trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23266aafbca0013aabef293266aafbca6499aabef299288005bca64b0fbf6eaa32c3efdbaa4ca20016f2a3288005bca
noncomputable def c1943trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64b05be955800c16fa5564cb05be955992616fa5564ca3aabef29928eaafbca8ca3aabef2a32616fa556
noncomputable def c1943trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2393570250) c1943trlll c1943trllr
noncomputable def c1943trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ca2001657a32c3efa5568c98001657932c3efa5566498fbe955a3263efa5560030fbe955992c3efa556
noncomputable def c1943trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64a25bf657800896fd95e4ca25bf6579928eaaf95e8ca2001657a3266aaf95e4ca3aabe57a328eaaf95e
noncomputable def c1943trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728858577246) c1943trlrl c1943trlrr
noncomputable def c1943trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2417016939862) c1943trll c1943trlr
noncomputable def c1943trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x464001e2cc00055f7d279324001e2ce328befd95e0022fbf6579328befd95e64a2fbf65780000ca7483
noncomputable def c1943trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x946557de2ce4c955f78b3046557de2ce51900b78b3026402de2ce4c900b78b3046402de2cc09955f78b3
noncomputable def c1943trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549331556531) c1943trrll c1943trrlr
noncomputable def c1943trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x157df51c11900b7d47946402df51c09900b7d4793257ede2cc1195fb78b394657ede2ce4c900b7d47
noncomputable def c1943trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94657ede38e4c95fb78e304657ede38c0005fb78e3932557df51c11955f7d47946557df51c0995fb78e3
noncomputable def c1943trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41160768839) c1943trrrl c1943trrrr
noncomputable def c1943trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41170991283) c1943trrl c1943trrr
noncomputable def c1943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416077429086) c1943trl c1943trr
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1317547269034) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f7e96fd7df45beaafb80b7beabaabf4328065000b7d0c0018000), (unpackWindows 17 3 5 0x465864b0996000c4a3204652648099465164a29944008c64c649899300048000), c1943t⟩
theorem c1943tllll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllll.values = true := by
  decide +kernel
theorem c1943tlllr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlllr.values = true := by
  decide +kernel
theorem c1943tlll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416077417160) c1943tllll c1943tlllr (by decide +kernel) c1943tllll_closed c1943tlllr_closed
theorem c1943tllrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllrl.values = true := by
  decide +kernel
theorem c1943tllrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllrr.values = true := by
  decide +kernel
theorem c1943tllr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41170589617) c1943tllrl c1943tllrr (by decide +kernel) c1943tllrl_closed c1943tllrr_closed
theorem c1943tll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526782947969) c1943tlll c1943tllr (by decide +kernel) c1943tlll_closed c1943tllr_closed
theorem c1943tlrll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrll.values = true := by
  decide +kernel
theorem c1943tlrlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrlr.values = true := by
  decide +kernel
theorem c1943tlrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75520505461) c1943tlrll c1943tlrlr (by decide +kernel) c1943tlrll_closed c1943tlrlr_closed
theorem c1943tlrrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrrl.values = true := by
  decide +kernel
theorem c1943tlrrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrrr.values = true := by
  decide +kernel
theorem c1943tlrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415406341034) c1943tlrrl c1943tlrrr (by decide +kernel) c1943tlrrl_closed c1943tlrrr_closed
theorem c1943tlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728858556702) c1943tlrl c1943tlrr (by decide +kernel) c1943tlrl_closed c1943tlrr_closed
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75530329157) c1943tll c1943tlr (by decide +kernel) c1943tll_closed c1943tlr_closed
theorem c1943trlll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlll.values = true := by
  decide +kernel
theorem c1943trllr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trllr.values = true := by
  decide +kernel
theorem c1943trll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2393570250) c1943trlll c1943trllr (by decide +kernel) c1943trlll_closed c1943trllr_closed
theorem c1943trlrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlrl.values = true := by
  decide +kernel
theorem c1943trlrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlrr.values = true := by
  decide +kernel
theorem c1943trlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728858577246) c1943trlrl c1943trlrr (by decide +kernel) c1943trlrl_closed c1943trlrr_closed
theorem c1943trl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2417016939862) c1943trll c1943trlr (by decide +kernel) c1943trll_closed c1943trlr_closed
theorem c1943trrll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrll.values = true := by
  decide +kernel
theorem c1943trrlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrlr.values = true := by
  decide +kernel
theorem c1943trrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549331556531) c1943trrll c1943trrlr (by decide +kernel) c1943trrll_closed c1943trrlr_closed
theorem c1943trrrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrrl.values = true := by
  decide +kernel
theorem c1943trrrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrrr.values = true := by
  decide +kernel
theorem c1943trrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41160768839) c1943trrrl c1943trrrr (by decide +kernel) c1943trrrl_closed c1943trrrr_closed
theorem c1943trr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41170991283) c1943trrl c1943trrr (by decide +kernel) c1943trrl_closed c1943trrr_closed
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416077429086) c1943trl c1943trr (by decide +kernel) c1943trl_closed c1943trr_closed
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1317547269034) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 21321471217
noncomputable def c1944tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c50000281e4a25beeb218ae16fbac8c2b85beeb2132896fbac80000000060000496fbac800225beeb2232896fbac8
noncomputable def c1944tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x995f75c4504657dd58f65195f7563d00017dd711409900036150000000ca065190000615572400018540005f75c25
noncomputable def c1944tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549331526273) c1944tlll c1944tllr
noncomputable def c1944tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2326000038293157dd5fc41855f757f196157dd5fc418500b7e6d94657dd71155c95f75c45931402df9b658500b7e6d
noncomputable def c1944tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23266eafbaa4c980016eaa3260005baa4c99babeeab928800091e00000194e09326000050e8ca20002478004806591e
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3927210722178) c1944tlrl c1944tlrr
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75530460229) c1944tll c1944tlr
noncomputable def c1944trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x132c16fb556e4a20016f2a32616fb55600305bed5593288005bca4cb1babeeaa32c6eafbaae4b1babeeaa3288005bca
noncomputable def c1944trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3928eeaf95e0023babe579328eeaf95e8ca3babe5798ae000595ee4b05bed559328800595e8ca2001657b0ae000595e
noncomputable def c1944trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2417016943958) c1944trll c1944trlr
noncomputable def c1944trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251955f78b3946402de2cc09955f78b3046557de2cc09900b78b30464001e2ce51900078b35724001e2cc11900b78b3
noncomputable def c1944trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x572557de38c11955f78e3946557de38c00055f78e3046402df71e51900b7dc7572402df71c09955f78e3
noncomputable def c1944trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41071377863) c1944trrl c1944trrr
noncomputable def c1944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13268099) c1944trl c1944trr
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3337288618) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2df602defbaeeaf00ca00140018000), (unpackWindows 21 3 5 0x615c62b9c96232c26580030ae4a51902320265c946328a651002319313264b0a061526280048000), c1944t⟩
theorem c1944tlll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlll.values = true := by
  decide +kernel
theorem c1944tllr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tllr.values = true := by
  decide +kernel
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549331526273) c1944tlll c1944tllr (by decide +kernel) c1944tlll_closed c1944tllr_closed
theorem c1944tlrl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlrl.values = true := by
  decide +kernel
theorem c1944tlrr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlrr.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3927210722178) c1944tlrl c1944tlrr (by decide +kernel) c1944tlrl_closed c1944tlrr_closed
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75530460229) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944trll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trll.values = true := by
  decide +kernel
theorem c1944trlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trlr.values = true := by
  decide +kernel
theorem c1944trl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2417016943958) c1944trll c1944trlr (by decide +kernel) c1944trll_closed c1944trlr_closed
theorem c1944trrl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trrl.values = true := by
  decide +kernel
theorem c1944trrr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trrr.values = true := by
  decide +kernel
theorem c1944trr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41071377863) c1944trrl c1944trrr (by decide +kernel) c1944trrl_closed c1944trrr_closed
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13268099) c1944trl c1944trr (by decide +kernel) c1944trl_closed c1944trr_closed
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3337288618) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 2121479217
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ceccf3b03f230fcbc3f230337c0cd000c000f1c03c403f2
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3fcf380ff3c3fcc3ff3
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 8521479217
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f00f3833ce03fcc00cd3033400f1000c0c0300c3c403f2
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 14921479217
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20cf3b03f2f033403f230fc800cdc033400f1000c03030c03c4c0cd
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fcffccfff3fffcccff3f3fcc0ff33cf3bf3cec3fcc3ff3
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 21321479217
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f340fcd303340ff10ffc403cd003c40ff033fc003f0000c0c0f030fc033f1
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ff003ff00ffc0ffc3fce03fcc33ce00fc80ff203f3b003f
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 841495217
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fcb0cdcf34ccecc340f1c03433000c0c303cc00cd
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 841503217
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc034f3100c003130c40f1
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383f2c3373cd03c80ce
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 8521511217
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf3338f320fc8fcecf3730dc3340f100c0330c034c32
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 21321511217
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f383f30fc8c323cc8ccec33700dcc340f100c03f00fc73cd
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 841535237
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcbc0fdc03f4c0fd00fcb30f1c03c430f1cc0300030300c0300c003c400fd
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 841535337
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff3003f4c0fd00fc8300ccc030000c000c030303003000f1
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 841535357
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3303f403f20cf3800f1000c33030cc030c03d
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 841535377
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c8c0fdf03f4c0f2c00c400f1000c33030cc033c03d
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cfccf3f3fcfcff0ce3003bc00e3c33833ce
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 841535437
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff300fc833ce3c3f430fdcc3f7f0fd003c4f03cfc0f3f030000c0f030cc0f0c0fd
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 841535457
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff300fc830cecc33800f1300f7303c000c330303c0c4c0fd
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 841535537
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc30ff033fcccff3303c303f00ff0000c033f00ffc330fc
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff300fc80ff20cf38c3fd03ff40ff1cfff000f1303f4cffd
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 841535557
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fc833ce003c40030cc0f0c0fd
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 841535577
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcbc0fdc03f4c0fd00fcb003dc03c4003dcc0f000300c0c0303c003c400fd
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc0cec0338c0ce0cf380ff3
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 841543217
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f700f1000f4f031000c03031cc0c400f1
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c3f2f0fc803f2cc0f4c0fdf03f703f2
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1962tll c1962tlr
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3ceccf38f3cecc338c0cef033830ce0cf380ff3
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 8521551217
noncomputable def c1963tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f103cc03f30000c03330cccc33f30
noncomputable def c1963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c1963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1963tll c1963tlr
noncomputable def c1963trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ecfc3b300e0cc3b330eccfc83ff2cf3c803f20cfcb3ff2
noncomputable def c1963trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cf0ff3b3fcecf33833ceccf380ff3
noncomputable def c1963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1963trl c1963trr
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1963t⟩
theorem c1963tll_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tll.values = true := by
  decide +kernel
theorem c1963tlr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tlr.values = true := by
  decide +kernel
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1963tll c1963tlr (by decide +kernel) c1963tll_closed c1963tlr_closed
theorem c1963trl_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963trl.values = true := by
  decide +kernel
theorem c1963trr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963trr.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1963trl c1963trr (by decide +kernel) c1963trl_closed c1963trr_closed
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1964M : Machine 4 := unpackMachine4 21321551217
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd303f40ff1300f4c3fd300c43ff0cffc333f0000c033f003fc000f1
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc3ff03fcc3fcecff38c0ff0cf3b300ecc33803f20c3cb30f203fcb33ce
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 2121559217
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3bc3f200f3b03f2f03f403f230fcb00fdcc3c400fdc03c40030300c000f10c3c4c0fd
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300ffffcc300fcffcfcff30ffccfff3c3fcff3ce03fcf33cef0f3833ce3cf38cff3
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 14921559217
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03fcc0fcf03f0cf3bf0fd00fc80ff3cc3f4c0fd0c3f7f030000c0f030003c4f0fd
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 841575217
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83fdcff4ccec0f40f10fc43f000c0cf03fc30fd
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 841583217
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f38fce0fc83fdcff4cce03f4ff1c0f4cf100c00f10fc70fd
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 8521591217
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf33383f23fc8fcecff733dc3f40f100c0330c0f4cf2
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 21321591217
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff33383f23fc8fcecff703dc3f40f100c03f00fc4cf2
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 2127847337
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc0cf00f3833ce03fcc00f10c3c4000c000c0c030c003003f2
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 2127847457
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf3800ce30fcbc3f2c033b00f100fc83031000c3003c003c703f2
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf3ffcffff30003fcff30ffcf0ff3fcf380ff333fcf3ff3
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 2127847537
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff000f1c0ff300fc00ff00ffcc00f00ff033fc003f0000c0c0f030fc000fc
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3c03cf03fccc0cf30f3c33ce03f3803f203fc43ff103fc83fce
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 3407855217
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38c3f2f0fc833cec003403f2000c000f1c03c703f2
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cfff3fffccc0cff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 3407895217
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc0cf00f3833ce03fcc000dc003400f1000c0c0300c3c403f2
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 3407975217
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f403fdc00f40ff10ffc400fd003c40ff033fc003f0000c0c0f030fc033f1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3c03cf03fccc0cf30f3c33ce03f3803f203ff70ffd03fc83fce
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 8527863217
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c43f1003403100c0c303cc0331
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cfce03c83f233383f3
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 8527871217
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033cc03300c3833ce003cf303200fc800f1000c0333003334300e
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 8527879217
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03c3f3003c30f33380cd0fc8f3000c0c3003c4fce
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 8527895217
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cfce0fcf30f0fc80f1033433000c0c303cc0cce
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 8527903217
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcccce3f3b00f03c80f10334f3000c0c300cc43f2
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 8527911217
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccb333233337303200cc800f1033c43330000c00330cccc00ccd
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc0ff33033cc033303cf330ecc038330e0cf380cf3
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 8527919217
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20334cf20fc8f3000c0c300cc00f1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3f383330fcf30f
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 8527943217
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c7cf1ffc7c3100c0c303cc3f31
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cfce03f43f233383f3
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 8527951217
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033cc0f303fcc33ce0cc3b330e300cc03f2333f73032003c400300ccc33330033f7300e
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 8527975217
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcccce3f3b00f03f40f10fc4f3000c0c300fc03f2
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 8527983217
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cfce0fcf30f0fc83f103f4f3000c0c3003c4cce
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 8527991217
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3f383f3cc3c0fd0fc8f3000c0c3003c4cce
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 8527999217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3f383f3cc3c0fd0fc8f3000c0c3003c4cce
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 9807847217
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3380f20fc8f3100c003130c40f1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f3f383f3003c30f
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 14927847237
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3b03ce30f3bc3f2c0fc8c3f200f3b30f1c03c430f1cc0300030300c0300c003c403f2
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffffcf3ff33ffcc00fff3fcf0ff333fcff3ceccf38f3ce03fcc3ff3
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 14927847277
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ffc0ffcc3cfc0330c3cc0ff33c03b303200fc800f1000c3300c300c833ce
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 14927847297
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0cf38c03303fcf3032000c3300c003c403f2
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 14927847377
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3bc00e0cf3b000ef0fc8000e3003b03f20c0c803f2003c400300c033300cc03c4c3f2
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffffcf3ff33ffcc00fff3fcf0ff333fcf0033fcf38003303fcc3ff3
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 14927847477
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc3fcf0ff303fc33ce03fcc30fffc0c800f13c0c8f03c000c3303cfc0f003f2
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 14927847497
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc0ff33c0cff033303fff03200fcbf03c000c3303c003c433ce
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 14927847597
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xc0ff0cf380ff3003c40030cc0f003f2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 16207855217
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3b03ce30f3bc3f2c0fc8c3f200f3b300dcc3c4300dc03c40030300c000f10c3c403f2
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffffcf3ff33ffcc00fff3fcf0ff333fcff3ceccf38f3ce03fcc3ff3
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 21327863217
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce0fc8cce0fcc3cd00340cd00c403033c0ff003c40f2
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 21327871217
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3383f10f343f20fc0ff000c00f033c00f1
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0f38fce0fcf03f
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 21327879217
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f3f383f303fc3f20fc43cd3fc003033c03f003c4cce
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 21327895217
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fcfce0fcf33f0fc80f10f34cf000c03303fc0cce
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 21327903217
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcccce3f3b03f03c80f10f34ff000c0cf00cc43f2
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 21327911217
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000fc033f0ccfc03cf0000c030f0cc3c33cf0
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3233f340f320fcc8c3cd003c40ff100f340fcd
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3ccf383fcecff3b3cce03fc83f0ecc33833ce
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f03fcccff3300fcc0ff
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 21327919217
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43cd33c8ff000c0cf00fc00f1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fce0ccf03f
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 21327943217
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd3fc3ff000c0cf0f3c3c31
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc3f3c0ff0ff333bcce3ff7ffd0fc8fce
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 21327951217
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0fc8ff000c0cf003c4cce
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 21327975217
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcccce3f3b03f0ff40f10fc43f000c0cf03fc03f2
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 21327983217
noncomputable def c2009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f33338fcec0fc3f10ff4ff000c0cf003c43f2
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  decide +kernel
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 21327991217
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0fc8ff000c0cf003c4cce
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 21327999217
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0fc8ff000c0cf003c4cce
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 22607847217
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcfce0fcc0ff3338ff10fc8cf100c00f10fc43ce
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 14934247297
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f10c0cb3032cc030030c000c0000c0c0300f0c
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff00fcc0ff3003fcc0330c33833ce000cc00f3
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 854343437
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c313fc3ff000c0cf0f3c033c
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccef338fce3ff7ffd33f7cfd0ff43f2
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 2134247497
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c803f203cf000f13c0cbf03c0ccf3c03c000c0c03c3c0f3333c
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c0ff30c33f30cffc0ccf0f33c33833cecc0cc33f3
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 8534247497
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33380f1f0c83f20cf0f3c00c0c3cf0f3f3c
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cff3ffccccf33cfcf33f3bfcef0cc3f3
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 11094247497
noncomputable def c2017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c003c30f033c
noncomputable def c2017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c3bff2fccbcf20fcbc0e
noncomputable def c2017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2017tll c2017tlr
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fff30fccff3333ccf33ccff3330cfcce3f3bfcef0cfcf3
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017tll_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tll.values = true := by
  decide +kernel
theorem c2017tlr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tlr.values = true := by
  decide +kernel
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2017tll c2017tlr (by decide +kernel) c2017tll_closed c2017tlr_closed
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 14934247497
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33380f1f0c83f20cf0f3c00c0c3cf0f3f3c
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcff3ffcccff33cfcf33f3bfcef0cc3f3
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 21334247497
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f0380f13ff3ffcf0c8f3cfcf3c3c00c0c3c0cf03fc
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3fcfff3f3fccf3f3cffcef338fcef0cc3f3
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 23894247497
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0effcbc0ef3cbc32fcc83f2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffffcc3f33fcccff33cfc33fcccfcef3383ceff3bcf3
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 857535237
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf30c0ccf033033cc3cfc3f3f0000c033f0ccfc3000c
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3d03ff43f3dcfcf4ff3dc3cf4cf3d003c700f103cf7cf3d
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 857535277
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43313cc40f13330fcc00c0cf03fc0c31
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccecf38fcecc380ce03c83f2c03b0ce
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 857535457
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffc33f3cfcfff0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fccccefff43f2f33bcfd0ff7f3d0cf4f3d33f4ffd
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 14943943217
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd3fc3ff000c0cf0f3c3c31
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3f30cfcf3f333bcce3ff7ffd0fc8fce
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 2150247237
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 4710247237
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf0300ccc33300c00c30300030c0c
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4cf1f3c7fcc0f333cc3f300f1
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2026tll c2026tlr
noncomputable def c2026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe3fcbff203f8cfe
noncomputable def c2026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trl.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trr.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 5990247237
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3c4c320fcb0f13f33fcc03c4cf1
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffe00cc3feffc8cfef3fb3fe
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3fcfff3003f0cf
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 8550247237
noncomputable def c2028tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26ed7fe4d2f1bb5ff9340000d7eb8924aa0003934546e000e4d1379000050c8de40001432f2500001800000000060292500001805524000143009b8003914
noncomputable def c2028tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc6ed7eb91331bb5fae44cc94d7eb91009bb5fae44546ed7eb912f25006da3ccc9401b68f2f1cb5ff9340272d7fe4d151cb5ff934cc72d7fe4d2f2535fae44
noncomputable def c2028tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3512131909940) c2028tlll c2028tllr
noncomputable def c2028tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8de436bd5f13990daf57c4e7836bffa239e0daffe84de436bd5f24ae0daffe84df836bffa331cb5fae445472d7eb912f1cb5fae44003836bffa237e0daffe8
noncomputable def c2028tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc6ed7fdbc409cb5ff6f1026ed7fdbc551bb5ff6f1bc6ed7fdbc400035ff6f1bc94d7fdbc537900036a90000000ca0554900036a98de4000daa732535ff6f1
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446266660220) c2028tlrl c2028tlrr
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42066751044) c2028tll c2028tlr
noncomputable def c2028trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92a201b6ef9378bfedbbe8de4ffb5ea93993fed7aa8e64ffb5ea80048065b9e0012ffb6e780000065382bc72d7fdbc731cb5ff6f10000ffb4e093793fed7aa
noncomputable def c2028trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8de2ffb7379398bfedcde0012ffb737a4a8bfedcde4de2ffb737951b806d7cabc6e01b5f2a4aa006d7ca4e62ffb6efa398bfedbbe026e01b5f2b31b806d7ca
noncomputable def c2028trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437595192254) c2028trll c2028trlr
noncomputable def c2028trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc6ff6be32f31bfdaf8cb0001f69d20c09bfdaf8cb546ff6be32d398bfedce68e62ffb7399378bfedce60012ffb739a4a8bfedce68de2ffb73980000ca7483
noncomputable def c2028trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13988dafd5f8e6236bf57e4a88dafd5f4de236bf57e3788dafd5fbc9436be34f3250daf8d35473f6be32ef1cfdaf8cbcc73f6be32c0048dafd5f
noncomputable def c2028trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42141939915) c2028trrl c2028trrr
noncomputable def c2028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446185127134) c2028trl c2028trr
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1450816042737) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd7fc6d7bfed00da01940018000), (unpackWindows 23 3 5 0x198e6f1caa39027398def1baa37026f255239927328de49bc954947314e631bc5378c951cc9579280048000), c2028t⟩
theorem c2028tlll_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlll.values = true := by
  decide +kernel
theorem c2028tllr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tllr.values = true := by
  decide +kernel
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3512131909940) c2028tlll c2028tllr (by decide +kernel) c2028tlll_closed c2028tllr_closed
theorem c2028tlrl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlrl.values = true := by
  decide +kernel
theorem c2028tlrr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlrr.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446266660220) c2028tlrl c2028tlrr (by decide +kernel) c2028tlrl_closed c2028tlrr_closed
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42066751044) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028trll_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trll.values = true := by
  decide +kernel
theorem c2028trlr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trlr.values = true := by
  decide +kernel
theorem c2028trl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437595192254) c2028trll c2028trlr (by decide +kernel) c2028trll_closed c2028trlr_closed
theorem c2028trrl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trrl.values = true := by
  decide +kernel
theorem c2028trrr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trrr.values = true := by
  decide +kernel
theorem c2028trr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42141939915) c2028trrl c2028trrr (by decide +kernel) c2028trrl_closed c2028trrr_closed
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446185127134) c2028trl c2028trr (by decide +kernel) c2028trl_closed c2028trr_closed
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1450816042737) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 12390247237
noncomputable def c2029tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c2029tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3333f0cf03030ccc300cc
noncomputable def c2029tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2029tlll c2029tllr
noncomputable def c2029tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1cf30fccff330f1
noncomputable def c2029tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c8f32ffc4c32f0cbf32
noncomputable def c2029tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2029tlrl c2029tlrr
noncomputable def c2029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2029tll c2029tlr
noncomputable def c2029trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe3fcbff233f83fe
noncomputable def c2029trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff330fcf33330cfc330cccf33
noncomputable def c2029trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2029trll c2029trlr
noncomputable def c2029trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fffcc00fc03fc0f
noncomputable def c2029trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2029trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c2029trrl c2029trrr
noncomputable def c2029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2029trl c2029trr
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tlll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlll.values = true := by
  decide +kernel
theorem c2029tllr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tllr.values = true := by
  decide +kernel
theorem c2029tll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2029tlll c2029tllr (by decide +kernel) c2029tlll_closed c2029tllr_closed
theorem c2029tlrl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlrl.values = true := by
  decide +kernel
theorem c2029tlrr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlrr.values = true := by
  decide +kernel
theorem c2029tlr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2029tlrl c2029tlrr (by decide +kernel) c2029tlrl_closed c2029tlrr_closed
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2029tll c2029tlr (by decide +kernel) c2029tll_closed c2029tlr_closed
theorem c2029trll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trll.values = true := by
  decide +kernel
theorem c2029trlr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trlr.values = true := by
  decide +kernel
theorem c2029trl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2029trll c2029trlr (by decide +kernel) c2029trll_closed c2029trlr_closed
theorem c2029trrl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trrl.values = true := by
  decide +kernel
theorem c2029trrr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trrr.values = true := by
  decide +kernel
theorem c2029trr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c2029trrl c2029trrr (by decide +kernel) c2029trrl_closed c2029trrr_closed
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2029trl c2029trr (by decide +kernel) c2029trl_closed c2029trr_closed
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 14950247237
noncomputable def c2030tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2030tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2030tll c2030tlr
noncomputable def c2030trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2030trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2030trl c2030trr
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tll_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tll.values = true := by
  decide +kernel
theorem c2030tlr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tlr.values = true := by
  decide +kernel
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2030tll c2030tlr (by decide +kernel) c2030tll_closed c2030tlr_closed
theorem c2030trl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030trl.values = true := by
  decide +kernel
theorem c2030trr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030trr.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2030trl c2030trr (by decide +kernel) c2030trl_closed c2030trr_closed
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 17510247237
noncomputable def c2031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2031tll c2031tlr
noncomputable def c2031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2031trl c2031trr
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tll_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tll.values = true := by
  decide +kernel
theorem c2031tlr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tlr.values = true := by
  decide +kernel
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2031tll c2031tlr (by decide +kernel) c2031tll_closed c2031tlr_closed
theorem c2031trl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031trl.values = true := by
  decide +kernel
theorem c2031trr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031trr.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2031trl c2031trr (by decide +kernel) c2031trl_closed c2031trr_closed
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 18790247237
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3c7c320fcb0f13f33fcc03c4cf1
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2032tll c2032tlr
noncomputable def c2032trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffef0cc3feffc8cfef3fb3fe
noncomputable def c2032trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff3f0ffcff
noncomputable def c2032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2032trl c2032trr
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032trl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trl.values = true := by
  decide +kernel
theorem c2032trr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trr.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2032trl c2032trr (by decide +kernel) c2032trl_closed c2032trr_closed
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 21350247237
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd0dafe6406b8d7e75139ae35f9d4406b801b68f35ca0003934e46e000e4d39ae006da3c026e000e451379000050c8de40001432f250000180000000006029250000180e524000143000035f9d24
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35c88dafcdfe6b836be34c0048dafcdf0000329d20c09b806d7cae46e01b5f281ae0daf8d3d72201b6ef8000006538200120196e7937900036a90000000ca0794900036a98de4000daa75ca006d7ca
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3697175887460) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x735c06b9ae6800d7237026fae5237926f2e525ae440048000), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3697175887460) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 23910247237
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 25190247237
noncomputable def c2035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2035tll c2035tlr
noncomputable def c2035trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2035trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tll.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tlr.values = true := by
  decide +kernel
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trl.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trr.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 870271257
noncomputable def c2036tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00dfc33000f1c03c4f030000c03030cc0c0f0cc
noncomputable def c2036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2c00c803f2c0fc830cdc0334c0cdf033730cd
noncomputable def c2036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2036tll c2036tlr
noncomputable def c2036trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3ccff8f3fefcffb303e000fb003e300f833fe
noncomputable def c2036trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c2036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c2036trl c2036trr
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2036t⟩
theorem c2036tll_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tll.values = true := by
  decide +kernel
theorem c2036tlr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tlr.values = true := by
  decide +kernel
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2036tll c2036tlr (by decide +kernel) c2036tll_closed c2036tlr_closed
theorem c2036trl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trl.values = true := by
  decide +kernel
theorem c2036trr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trr.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c2036trl c2036trr (by decide +kernel) c2036trl_closed c2036trr_closed
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 870295257
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc30cd00fc833fe3c33000f1000c0f03000c33c00d
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 870375257
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7c03d03f30ffcc003c4fff03c330f3f0000c0f0f003fc0f3cc
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe03fcc03f203fc833fe03ff7cffd00ff7c3fd0cff43ffd
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 870383257
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f20cff8f0f1000c0f0cc003c7c03d
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 870263277
noncomputable def c2040tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f0cc000c700313c033f00c000c33030fc0c0f0cc
noncomputable def c2040tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f2c03cbc0f23c337f0cdc0037c00df0337c032
noncomputable def c2040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2040tll c2040tlr
noncomputable def c2040trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cc33feccffbf3fe0c3fb30fef0fcbc03efc0fbf0fe
noncomputable def c2040trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcf0ff3f3fccfff33cfcff3f300fcf03f3f0fcc0ff3
noncomputable def c2040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2040trl c2040trr
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2040t⟩
theorem c2040tll_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tll.values = true := by
  decide +kernel
theorem c2040tlr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tlr.values = true := by
  decide +kernel
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2040tll c2040tlr (by decide +kernel) c2040tll_closed c2040tlr_closed
theorem c2040trl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trl.values = true := by
  decide +kernel
theorem c2040trr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trr.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2040trl c2040trr (by decide +kernel) c2040trl_closed c2040trr_closed
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 870295277
noncomputable def c2041tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c33cf03fcc03f30cfcc3ff303ccc03330cccc3f030000c3303000cc3f330
noncomputable def c2041tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc33ff0cfcc33330c3cc333f0cf0c30030c30c30f00ccffc3300cfc030330c
noncomputable def c2041tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c2041tlll c2041tllr
noncomputable def c2041tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4c0cdfff333fcc3ff3000f13cf33fcccccf333ccc3c333f0cc3f333f3cc
noncomputable def c2041tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f34c032f0f37fccd30f34cfcdcf337cccd0f3340ccd3c337f0cd33334fccd
noncomputable def c2041tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2041tlrl c2041tlrr
noncomputable def c2041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c2041tll c2041tlr
noncomputable def c2041trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc8c03ef0fc803f230fc8cff2333c80cf2c33c8c0f2003cb00f2f03cbccf2
noncomputable def c2041trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333fbccfe3c3f830fecc3fbf0fe303f8cf3ef3cf8c33e3c0fbf03ef0cfbc0fe
noncomputable def c2041trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2041trll c2041trlr
noncomputable def c2041trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff830f30fff8cffef3ff8fffe3cffbc3fe0cffbfcfecf3f8fcfe30ffbf3fe
noncomputable def c2041trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff30ffcff3f303fcf3ff3ccfcfc3f30cfcc03f33c3cff0f330fccf3f3
noncomputable def c2041trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2041trrl c2041trrr
noncomputable def c2041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2041trl c2041trr
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c2041t⟩
theorem c2041tlll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlll.values = true := by
  decide +kernel
theorem c2041tllr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tllr.values = true := by
  decide +kernel
theorem c2041tll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c2041tlll c2041tllr (by decide +kernel) c2041tlll_closed c2041tllr_closed
theorem c2041tlrl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlrl.values = true := by
  decide +kernel
theorem c2041tlrr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlrr.values = true := by
  decide +kernel
theorem c2041tlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2041tlrl c2041tlrr (by decide +kernel) c2041tlrl_closed c2041tlrr_closed
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c2041tll c2041tlr (by decide +kernel) c2041tll_closed c2041tlr_closed
theorem c2041trll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trll.values = true := by
  decide +kernel
theorem c2041trlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trlr.values = true := by
  decide +kernel
theorem c2041trl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2041trll c2041trlr (by decide +kernel) c2041trll_closed c2041trlr_closed
theorem c2041trrl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trrl.values = true := by
  decide +kernel
theorem c2041trrr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trrr.values = true := by
  decide +kernel
theorem c2041trr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2041trrl c2041trrr (by decide +kernel) c2041trrl_closed c2041trrr_closed
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2041trl c2041trr (by decide +kernel) c2041trl_closed c2041trr_closed
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2042M : Machine 4 := unpackMachine4 870303277
noncomputable def c2042tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c3f330cfcc3ff30cf0c3fc30000c33030fc0c33330
noncomputable def c2042tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc030300ccc030f00cfcfc33ff0cf3c3fcf0ccfc3fff0
noncomputable def c2042tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2042tllll c2042tlllr
noncomputable def c2042tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33f30c0fc333f0c0cc33330ccf030fc0cff030f30c
noncomputable def c2042tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3333cc3cf33f3cccf330fccccc330f0ccfc333fccc
noncomputable def c2042tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c2042tllrl c2042tllrr
noncomputable def c2042tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2042tlll c2042tllr
noncomputable def c2042tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc43331cccc4f331cc0c4f031fff3000310c0c7f031
noncomputable def c2042tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c037c00d0c037300d003c4000dcfcc4ff31ffcc4c00d
noncomputable def c2042tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2042tlrll c2042tlrlr
noncomputable def c2042tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc37fc0d0cc37330d0f0373c0d03034cc0df3034fc0d
noncomputable def c2042tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccdf0334f0cdfc337ff0d0fc373f0d3fc34c0cd
noncomputable def c2042tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c2042tlrrl c2042tlrrr
noncomputable def c2042tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2042tlrl c2042tlrr
noncomputable def c2042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2042tll c2042tlr
noncomputable def c2042trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff34cfcdf3f34ffcdf0f34f3cd3f337fccd30f37f3cd
noncomputable def c2042trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cbcf32003c8c0f230ccbc332f00c8cc32f30c8cf32
noncomputable def c2042trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2042trlll c2042trllr
noncomputable def c2042trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8c03ef00f8f03ef0fc8cff2f33c803f230fcbcff2
noncomputable def c2042trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfbf33e33cfbcf3e30cfbc33ef30f8fc3eff0f8f33e
noncomputable def c2042trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c2042trlrl c2042trlrr
noncomputable def c2042trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c2042trll c2042trlr
noncomputable def c2042trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fbf0fe033f8ccfe0c3fb30fe003f8c0fef03f8f0fe
noncomputable def c2042trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff8f3fefcff8cffe30ffbc3fecf3f8fcfeff3f833fe
noncomputable def c2042trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2042trrll c2042trrlr
noncomputable def c2042trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3cc3ccf0f33fffbfffe0c3cff0f3
noncomputable def c2042trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcff3f30cfcf33f33cfcc0ff3
noncomputable def c2042trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2042trrrl c2042trrrr
noncomputable def c2042trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2042trrl c2042trrr
noncomputable def c2042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c2042trl c2042trr
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c2042t⟩
theorem c2042tllll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllll.values = true := by
  decide +kernel
theorem c2042tlllr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlllr.values = true := by
  decide +kernel
theorem c2042tlll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2042tllll c2042tlllr (by decide +kernel) c2042tllll_closed c2042tlllr_closed
theorem c2042tllrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllrl.values = true := by
  decide +kernel
theorem c2042tllrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllrr.values = true := by
  decide +kernel
theorem c2042tllr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c2042tllrl c2042tllrr (by decide +kernel) c2042tllrl_closed c2042tllrr_closed
theorem c2042tll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2042tlll c2042tllr (by decide +kernel) c2042tlll_closed c2042tllr_closed
theorem c2042tlrll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrll.values = true := by
  decide +kernel
theorem c2042tlrlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrlr.values = true := by
  decide +kernel
theorem c2042tlrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2042tlrll c2042tlrlr (by decide +kernel) c2042tlrll_closed c2042tlrlr_closed
theorem c2042tlrrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrrl.values = true := by
  decide +kernel
theorem c2042tlrrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrrr.values = true := by
  decide +kernel
theorem c2042tlrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c2042tlrrl c2042tlrrr (by decide +kernel) c2042tlrrl_closed c2042tlrrr_closed
theorem c2042tlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2042tlrl c2042tlrr (by decide +kernel) c2042tlrl_closed c2042tlrr_closed
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2042tll c2042tlr (by decide +kernel) c2042tll_closed c2042tlr_closed
theorem c2042trlll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlll.values = true := by
  decide +kernel
theorem c2042trllr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trllr.values = true := by
  decide +kernel
theorem c2042trll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2042trlll c2042trllr (by decide +kernel) c2042trlll_closed c2042trllr_closed
theorem c2042trlrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlrl.values = true := by
  decide +kernel
theorem c2042trlrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlrr.values = true := by
  decide +kernel
theorem c2042trlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c2042trlrl c2042trlrr (by decide +kernel) c2042trlrl_closed c2042trlrr_closed
theorem c2042trl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c2042trll c2042trlr (by decide +kernel) c2042trll_closed c2042trlr_closed
theorem c2042trrll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrll.values = true := by
  decide +kernel
theorem c2042trrlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrlr.values = true := by
  decide +kernel
theorem c2042trrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2042trrll c2042trrlr (by decide +kernel) c2042trrll_closed c2042trrlr_closed
theorem c2042trrrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrrl.values = true := by
  decide +kernel
theorem c2042trrrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrrr.values = true := by
  decide +kernel
theorem c2042trrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2042trrrl c2042trrrr (by decide +kernel) c2042trrrl_closed c2042trrrr_closed
theorem c2042trr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2042trrl c2042trrr (by decide +kernel) c2042trrl_closed c2042trrr_closed
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c2042trl c2042trr (by decide +kernel) c2042trl_closed c2042trr_closed
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 870375277
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd562000f3753790003cb55562000f37409b80797c806aa01e7512baa8079d440000000ca041aa807953c026e000e45000065f9d24aaaa00014300000000180bc9a0000602b1b8000180aeaa0001432aaa8079d44
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2baa80078abaaaa001e2ac1aa80078ab00343cbeb9955d0003ae6d574000eb980000ca748300120196e795588000b9ed5620002e78000006538255540000e0b55500003824de40001a3b5550003ae6
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1223883997) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e5e01940018000), (unpackWindows 13 3 5 0x6aba5574006809bd75506ab55553796ab15563aaa80048000), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1223883997) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 870383277
noncomputable def c2044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcccff3033ccccf30f3cccc03330cc000c33030fc0c0f0cc
noncomputable def c2044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd3c3f73ff13ffc4c0fd3cfc40ff1003c433f1ccfc43ff1
noncomputable def c2044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2044tll c2044tlr
noncomputable def c2044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e303f80ff2300fbc03ef3ff4c032ccff40ffd33ff403f2
noncomputable def c2044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f303fcc3ffecfff830f303ff8cffe30ffbc3fe0cffbcffe
noncomputable def c2044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c2044trl c2044trr
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2044t⟩
theorem c2044tll_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tll.values = true := by
  decide +kernel
theorem c2044tlr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tlr.values = true := by
  decide +kernel
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2044tll c2044tlr (by decide +kernel) c2044tll_closed c2044tlr_closed
theorem c2044trl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044trl.values = true := by
  decide +kernel
theorem c2044trr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044trr.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c2044trl c2044trr (by decide +kernel) c2044trl_closed c2044trr_closed
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 2150247297
noncomputable def c2045tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf33ccc0f300cc00c000cf0330cc
noncomputable def c2045tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8ff2ffc83f203c70f130cb3f2
noncomputable def c2045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2045tll c2045tlr
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfc03c0cf0f3fff3cfccff3c0ccffefff80330fcc00f
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tll_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tll.values = true := by
  decide +kernel
theorem c2045tlr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tlr.values = true := by
  decide +kernel
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2045tll c2045tlr (by decide +kernel) c2045tll_closed c2045tlr_closed
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 5990247297
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8ffeffcb3f23fc8cfe30c80f1c3c7ccc00c3c0cff303f2
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cf003cff3ffcc3f300cf033cfcf00f
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 12390247297
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc320c0cbf0320f0c8ffcc000c0f0cc3cf3000f1
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffc833fe0fffbf3f2fc3c803f20cfc83ff2
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff003c0c0ff303cff3300cccf33303ccc0ff3
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf3cf3c0fcff3f3c03cf0033fc0cf3c33fc3cf
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 18790247297
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cbfcc00c3c0cf3300f1
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfecfc8ff2ffcbcfe
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2048tll c2048tlr
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfc330fcf3f3ffcc0ff
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 22630247297
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc33fe03fccf0f1000c0f0cc003c403f2
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 23910247297
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f8ff2ffc83f233cbcf2cfcb0f1ff300f1f330030f030ccc3f30c32
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0ffcff30fcf3f3fff83fecff8ffec0cfff3
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 870247337
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2ff300f133f8f0cfc30c0c00c000cf033ccc
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 870255357
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccc3c03f000c303003c33f0
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3f233f83fe303430d33c43f13fc4f0d
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 870295357
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8c0d3c343f200c7cccff33c0c00c000cfc300f1
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 870303357
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8c0d3c343f203c7fcc00c7f0c00c3c0cf33000d
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 870311357
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f333f833e3cf8ffe00f83320fc83cd0334ccd3f34c3e
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 870375357
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8c3d3cf43f20cc7cccff33f0c00c3c0c03300f1
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 870383357
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc8f3d03f4cfe0fc7fcc03c7f0c00c3c0cf330c3d
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 870391357
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff83f230f4f3d03c80fe
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 870263377
noncomputable def c2059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d3003400f1000c70031c03c4f0cc3c033f00c3c3c000303c0c3f030fc3c3f0cc
noncomputable def c2059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc803f2c0fc8c0f2003cb00f2f03c8f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c2059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2059tll c2059tlr
noncomputable def c2059trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffb33fe3cffbf0fecc3f8f0fe0cffbf33ecccf8f33efc0f8303ecc0f8f03e0ccf830fe
noncomputable def c2059trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c2059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2059trl c2059trr
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2059t⟩
theorem c2059tll_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tll.values = true := by
  decide +kernel
theorem c2059tlr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tlr.values = true := by
  decide +kernel
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2059tll c2059tlr (by decide +kernel) c2059tll_closed c2059tlr_closed
theorem c2059trl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059trl.values = true := by
  decide +kernel
theorem c2059trr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059trr.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2059trl c2059trr (by decide +kernel) c2059trl_closed c2059trr_closed
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 870295377
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3030cfc33cccf3c3ff000c3c30fcc3c0c
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30fc8c3e3334fcd00c8f3e
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 870303377
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e33f8ffe03c83f20c34ccd3f34c3e
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 870311377
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f1f033f0cf333cf03fc3f3000c3c3033c3ff0
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0fc8c3e0f34fcd0cc833e
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 870375377
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0cf3303ccf3c3ff000c3c30fcc3c0c
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30fc8c3e33f4ffd0cc8f3e
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 870383377
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7ff000c3c30f3c3c0c
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3e0ff4ffd0fc8f3e
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 870391377
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccf3c0ff000c3c3033c3ff0
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fccf3e33f83fe0fc8c3e33f43fd3ff433e
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 2150247397
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccc3c03f000c303003c33f0
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3cffe0fccc0f0fc8cfe33c43f13fc43fe
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 8550247397
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f333fcc03c7c0c00c03300033f0c
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0330fc8cfe3ff83f3
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 12390247397
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c323cc8cf2f333fcc00c3c0cfc300f1
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3c0cf0ccc3f333f8ffe00cc00f
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 16230247397
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3ff83f233f83f3f3c7c3103c7ccc00c3c0cff33ff1
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 21350247397
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7f0c00c03f0f0300cc
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fccc3f3cfcffe0fc8ff233f8333
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 23910247397
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fcffe0fc80fe33f83f3
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 25190247397
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f333f8ffe30fffcc03c7f0c00c3c0cf3303f2
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 870263437
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcff0fef03c803f20cff8f0cd003c7c00d3c3f00030fc0c3f03cc00c7f0cd
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 870295437
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcffcd0fc8cfef3343cdfff00f13334fcd
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 870303437
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3034031f3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f303c83f233fbccd3f37f0d0c34f0d3337fcd
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 870311437
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf13337cfcf0f3f3cfff3cf03fc3f3000c3c3033c3ff0
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff83f230fbfcd0f34fcd0cc833e
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 870375437
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffef3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 870383437
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe3ffbffd0ff4ffd0fc8cfd03c43f1f3f0030f0c3c3cfff3cfd
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 870391437
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff8cfef3f43f20ff80f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 870255457
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03fcc33fefc03403f23cff800f13c3c4f0fc000c3c030fc3f3f0f1
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 870295457
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7ffcf0c40f13cf3f3c00c0c3cf0f3cfc
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f8ffefff83f2f037ccdff34cfe
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 870303457
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400dfcc40f1f3c7ffc00c7f3c00c3c3cf3f3c31
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f333fbcfe3ffbfcd03cbf0df034f0df3343f2
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 870311457
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3fc3ff0f0f0cf000c3c30fcc3cf0
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f230fbfcdf3343cd3f34332
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cfcfe3cfbf3e33f8ffe
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 870375457
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfe3ff83f2f3f7ffd33f80f1fff3c31f3f0030f0f0cfc3ff3c3d
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 870383457
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f1f0f7ffc00c3c3cf3f3c31
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfe3ff83f20ff4ffdfff4cfe
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 870391457
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe33fbffd0fcbcfef0f7c3103c7cfc00c3c3cfff3cfd
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 870271477
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33403f2f033400cdc0334f0cd003c4f0fcfc3f33030000c03030fc0c300f1
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ff3fcff80ff3f3fcff03e0cffb003ef0fc8003ef00fb33fe
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 870311477
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cde000e8b40998071a35026718c634000cc6318d00000000ca0409b80718d0026638c63400998003794000000006026f580001804cda000e34000c8e318d0
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x329d20c0004687483000118d329809980746be001238d2f39337800058e001201966780000065382001238c69740004631a65000118d0e08004c63499e
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281563213) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118d23188e3100e201940018000), (unpackWindows 4 3 5 0x26699bc0048000), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281563213) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 870351477
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc03f2fc0f833fe003c4f0fd000c3f0303c3f3f0fd
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 870383477
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c66dbb6372af98eed8dc9c663bb6372af9b6ed8dc026a000de5009ab6f979400000000602af580001809c56000060271980038dc
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabe776ddb1409addb76bdabe601ddb1671980776c57ce2000eeb63388003bad0000dbe4a040005db7ca54d5e000eeb409a80776bd
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17c94e080048eedbd50012dbb6f5400000653824d5edbb6f35f38b6edbcd4d5e3bb6f35f388eedbcd8ce23bb6f36338b6edbcd
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1929d20e338ddb79b64d5f76de7980000ca74837ce201de6da33880779b68ce200016380048065a9e00137c96a79f38ddb79b6
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161806) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687002965701) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x36f9bb6e01ddb768eedbe4a01940018000), (unpackWindows 8 3 5 0x26b38ceaf9c6717ce29abc0048000), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161806) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687002965701) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 870391477
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03fcc33fe00fcbf03e3cff800f13c3f4f0fc000c3f030fc3f3f0fd
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 2150247497
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3030c0f30fc
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc8cf1fff00f1c3c7cf1
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0cc3f3cff8ffe33fbcfe0ffbffe
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffccc0ff03fccf
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 5990247497
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cbffc00c3c3cf3f00f1
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffefff8cfecfc8ff2ffcbcfe
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2093tll c2093tlr
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3fc0f003f00f3fcfc330fcf3f3ffcc0cf
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 12390247497
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fff800330ffc803f20cfc833fe0f0c800f10c0c8f3fc000c0f0fc3fff030f2
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcffcf3c0fcffc33cff0f0033c03cfff03ff00f0f03c300f03fcc000f3c03cf30f
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 18790247497
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcff0fccffef0cfc3f0fc80f1f0cbcfc00c3c3cfff0cfe
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 21350247497
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff3ffc03c7cfc00c3c3c33f03fc
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f333f8ffef0cfc3f
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 23910247497
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f1f0c83f2f3f0ffc00c3c3c33f3ffc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3ffc330ff8ffefff83f3
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 25190247497
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc320fcbffc00c3c3cf3f00f1
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 870247537
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc80f10fc4cfe3ff3cfc0ff3c3c00c03f033f3ffc
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 870255557
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00c303cf0f0cfc
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3f233f83fe33343cd33c43f13fc4fcd
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 870263557
noncomputable def c2101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d30337000d003c700f130037f0fc000c7f03c000c0f03c3c3f30031
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f200fcb00f2fcf3400f2303c833cdccf34f0cd0c33730cdfc334f3cd
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2101tll c2101tlr
noncomputable def c2101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcff3feccff8f3fe00fccf0fefc3f830fe30fcbc3f2cc3f833fe
noncomputable def c2101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3f30cfcf33f3fcfcccff3
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2101t⟩
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tll.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlr.values = true := by
  decide +kernel
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trl.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trr.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 870295557
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f23334fcd33fbcfcfff033c00c3c3cfcf00f1
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 870303557
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8ccd3f343f203c7ffc00c7f3c00c3c3cf3f030d
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 870311557
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0fc8c3e0f34fcd0cc833e
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 870375557
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f233f4ffd33fbffc03c7cfc00c3c3c0ff03f1
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 870383557
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f20ff4ffd33f80f10fc7cfc00c3c3cfff0cfd
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 870391557
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8ffe0fc83fd3ff4cfe03c4ffcfff0cfc00c3c3cf3f0cfd
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 870247577
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ffbffc00c3c3cf3f00f1
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 5990247597
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffef3f8ffeffcb3f23fc8cfe30c80f1c3c7cfc00c3c3cfff03f2
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 12390247597
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c323cc8cf2f3f3ffc00c3c3cfcf00f1
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0ccc3f333f8ffe00cc30f
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 14950247597
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfe3ff83f3fff00f100c3c3cf3f03f2
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 18790247597
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ff0cc3f333fccfef0c83f2fff0030f0f3cfc03c4ffe
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 21350247597
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 23910247597
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 25190247597
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 873455257
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3c3c7f0f1fc0370031000c3c030f003000f1
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fcff8f3f3fcfcc33fef03c803f2fc3f8f3fe
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 873455277
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334f0f13c034f031000c3c030f003000f1
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf33fef03cf30fe00fcb303e0c3f833fe
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 873455337
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c70cccf3030c003300ccc330f03cc3f30f0c0030c0c0c30ccc33f0
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff8cfeff343f20ffbccd0334ccdf037cf13fc7ff1fc34fcd
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 873455357
noncomputable def c2119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300ccc330f000c3030ccc33f0
noncomputable def c2119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c7f3130c7c313cc40f1
noncomputable def c2119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2119tll c2119tlr
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfe03f8cfe0ffbfcdf334fcdfc34c0df034f0d33343f2
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2119t⟩
theorem c2119tll_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tll.values = true := by
  decide +kernel
theorem c2119tlr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tlr.values = true := by
  decide +kernel
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2119tll c2119tlr (by decide +kernel) c2119tll_closed c2119tlr_closed
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 873455437
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f0cdc03c400cdc0337003cf00f33030000c03030000f000f1
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff30cffb33fe00fcb03f2f0fcbf3fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 873455457
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33430f1cc3c7300df00f33031000c0c030300f000f1
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff330ffbc3fe0cffbc0fe3c33403f2303f803fe
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 873455537
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe0fc8cfe3ff83cd3f34ccd0fc7c0df337fcd
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 873455557
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1c3f33fc00c3030c0f00f1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffeff343f23337ccd3f34cfe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 873455597
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd3f37c0d33c7cf133373fcf0c703c00c3030c3f00f1
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcc3fe3ff8cfe0fcbc3ef3fbffe
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 8553479217
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c0ff300fc833fe0003c00cd0c334f030000c03030003c4f0cd
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 14953479217
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f0334f0cdfc33700f1003373030000c03030003c700cd
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fcfff3fffcc003f03fcf0ff30cffb33fefcffbcff3
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 21353479217
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f343fcd0cf340ff13c334f3cd3ffc00ff00ffc033f0000c0f0f03cfc000f1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc0ff3f00fc33fe00fc80ff20fffbc0ff
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 873495237
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c0c0c30f0cc3c03f000c303003c33f0
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3f233f83fef334fcd3fc7c0d3337fcd
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 873495337
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2f337fcd33f80f1f034c0c00c000c3c33f0d
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 873495357
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2f337fcd33f800df034f0c00c0c0c03c7f0d
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 873495377
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df037cf1fcc40f1ffc4c31f0c4c0c00c000c3c30f31
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cf80fe3ff83f200fbfcdfc37ccd00c8c3e
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 873495437
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcffcd0fc8cfef3343cdf037f0d3334fcd
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 873495537
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffeff37f0df3343f20fc40fc03c4c3c00c03f03cf3c0d
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 873495557
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbccdff34cfefc340f1f034c3c00c03303cf00cd
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 873495577
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df034f3c00c003c30f00f1
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff83f2f337fcd03c80fe
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 873503217
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03cbccdff343f23c34c0df0340f100c00310037f0d
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 2153519217
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1f0340f133c43f1c3c03f000c303003c33f0
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3cffe0fccc0f0fc8cfef334fcdff343fe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 873535237
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03fcc33fefc3f403f23cff8f0f1fc3c7f00c000c3c030003c4f0fd
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 873535337
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcfffd0fc8cfe33f7cfd03c7c3dfcf4ffd
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 873535537
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ffbcfd0fc7c3d33f7ffd
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 2153559217
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fc03cf3fe00fc833fefcffbf0f13c3f400f1000c3c0303c3c7f0fd
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 14953559217
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f00fc833fe03fccf0fd000c3f030003c7f0fd
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 873575237
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f23c3f400f1c03c7f0fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3fe03fcf33fef0fc833fe3cffb0ff3
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 873575257
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ffb3fdc3f7cfd0ff7ffd
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 873575337
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2f3f7ffd33f80f1f0f4ccc00c030c3f33f3d
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 873575357
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffefff7f3df3f43f2f0f40f10fc4ccc00c00f03f3033d
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 873575377
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3dfcf4ff133c7cf1ffc7c31fcc43cc00c0ccc3f300f1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3fe3cf8cfe3ff83f230fbffdf3f4ffd0cc833e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 873575437
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ffbffdf0f4cfdf3f43f2
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 873575537
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbcfdfff4cfe0fc4ffc03c4cfc00c03f00ff3c3d
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 873575557
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc83fdfff4cfef0f40f10fc4cfc00c03f03ff3cfd
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 873575577
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8ffe0fc8ffdfff4cfe33f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 873583217
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f23ff7ffd33f8cfdf3f43f100c00f1f0f43fd
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2153M : Machine 4 := unpackMachine4 2156647257
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c0ff33c33cf3f3fc3f833fefcfcff03ef03c803f2003c40030f00330031fc0c8f0fe
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 2156647457
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303e3c0cbf03200fcb3031000c0c03cf00f000f1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33c33fe303fbc0fe3c3f80ff3
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 8556647237
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc4f0cfc300f10fc33f000c00f0c3c030c
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefff83f333fbcfef0c83f2f0f83fe
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 8556647257
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc320fc73f1fccbf0c03c430c00c03303c330f1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf0fccccf0f3fcfe3ffbf3effcbc3e33fbffe
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 8556647277
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2fc300f100c030c3c33c32
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333fffe33fbcfe3ff83f3
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 8556647297
noncomputable def c2158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7330c3cc33f30c30c33c30c000c0030cc0c30330c
noncomputable def c2158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f8303ecc0fbf03ec0fc8c3f23c0cbf03200fcbc3f2
noncomputable def c2158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2158tll c2158tlr
noncomputable def c2158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fccc0f3f03cc0ff3fcff800f30cffb33fe3cffb00f3
noncomputable def c2158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33cfff3f3fcc3ff3cffcffff3
noncomputable def c2158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c2158trl c2158trr
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2158t⟩
theorem c2158tll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tll.values = true := by
  decide +kernel
theorem c2158tlr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlr.values = true := by
  decide +kernel
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2158tll c2158tlr (by decide +kernel) c2158tll_closed c2158tlr_closed
theorem c2158trl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trl.values = true := by
  decide +kernel
theorem c2158trr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trr.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c2158trl c2158trr (by decide +kernel) c2158trl_closed c2158trr_closed
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 8556647337
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203c7c32fcc830c3c30c0c00c000cf033f0c
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c3f3333fccff3f8ffef0fbf3e33fbffe
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 8556647377
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcbff2fccbc323ccbcf200cbf0c03c430c00c03303c30c32
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c3f3033fccffffbcfe3ffbf3ef0f8f3e33f80f3
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 8556647397
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf20fc8f3230cbc32fccbf0c0c30f0c30300300cc000cf0300f1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033cc0ff03cccf0fcfffe00cfcfefcf8cfe3ff800f
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 8556647457
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf13fc7ff1fcf00f100c033c3cf0cf1
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff83f3333c3fef0f8cfef3f8ffe
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 8556647477
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff2fcc8cf2f3cbf3c03c433c00c03303cf3c32
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cffefff8cfef0fbf3ef3f83f3
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 8556647497
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c83f2f0fbf3c00c033c3cf00f1
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333fcf33ffbffe33cc3f3
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 8556647537
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3203c43f13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe0fcfccff3fbf3e33fbff2f3c83f2f0f8ffe
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 8556647577
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3e03cbcf20fc80f1f0c8f3c00c033cfcf3f32
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33fcfe3ff80fe3cfbf3e33fbffe
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 8556647597
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83f2fccbcf2ffcbf3c03c433c00c03303cf3c32
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fffe03cfcfefcf8cfe3ff83f3
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 14956647297
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fbf03200fc800f1000c3300cfc0333032
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ffc0ff3c3fc0ff30cff8c033f00ccc0ff
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 14956647337
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff0fcccff3ff8cfef3fbffe0fc80f1f0c8c0c00c000cf033c3e
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 14956647457
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffffbcfe3ff83f3f0fbc320fcbc3100c3c3c03c4cfe
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 14956647497
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefff83f333f83f2f0f80f100c3c3cf0cbcfe
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 14956647537
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333ffcfe0fcbc3e33f8ffe
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 16236655217
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc0df0c8cf100c303003c7cf1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 21356647237
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f8c3f2f0fc803f2c03c7f032c0fcbf3ccccf30f3ccf03300030c0030c0cc0cf3000f1
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffffccf0ffcffcfcff30ffccfff3c3fcff3fe03fcf33fefc3f833fe3cff8cff3
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 21356647277
noncomputable def c2175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c733cc3cf33f3cc30f33c3cc000c003ccc0f3033cc
noncomputable def c2175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8303ecc0fbf03ec0fc8c3f23c0cbf03200fcbc3f2
noncomputable def c2175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2175tll c2175tlr
noncomputable def c2175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fccf3fefcff80ff3fc3f833fe303fbc0fe3c3fb33fe
noncomputable def c2175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff0c3ff30ff3c3fcfff3f3fcc3ff3cffcffff3
noncomputable def c2175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c2175trl c2175trr
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2175t⟩
theorem c2175tll_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tll.values = true := by
  decide +kernel
theorem c2175tlr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tlr.values = true := by
  decide +kernel
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2175tll c2175tlr (by decide +kernel) c2175tll_closed c2175tlr_closed
theorem c2175trl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trl.values = true := by
  decide +kernel
theorem c2175trr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trr.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c2175trl c2175trr (by decide +kernel) c2175trl_closed c2175trr_closed
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 21356647337
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbf32ff303cc3f300f13c33c0c0c3000c00c03303033f0c
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff83f3f3fccfef3fbc3e0fcbff2fcf8ffe
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 21356647377
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c8332fccbcf20fc7fcc03c43cc00c03f03f33c32
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc0f30fcfcff3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 21356647397
noncomputable def c2178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00c00f00fc0ccc
noncomputable def c2178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbcf20fcbf3203c43f1f0c8cf2
noncomputable def c2178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2178tll c2178tlr
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3fc3f3fff8333f3fbc3efcf8cfe3ff833f
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178tll_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tll.values = true := by
  decide +kernel
theorem c2178tlr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tlr.values = true := by
  decide +kernel
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2178tll c2178tlr (by decide +kernel) c2178tll_closed c2178tlr_closed
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 21356647477
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff0fcccff3ff8cfef3fbffe0fc80f1f0c8ffc00c03fcfff3c3e
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 21356647497
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc320fcbffc00c03fc3ff00f1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc3f3f3f8ffefff8cff
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 21356647537
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4ffc00c03f00ff3ffc
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffef0f8cfef3fbffe
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 21356647577
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333fcffef3f83fefffbc3ef0c83f2fff00300ff0ffc03c4cfe
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 21356647597
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c83f23ff3ffc00c03f00ff00f1
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 2159847257
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23c3c7f0f1f03cb0031000c3c030f003000f1
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf03fcff00f3c33cf3f30cff8f3fefcffbf3f3
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 2159847457
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f830f1cc3c403f2f00f33031000c0c030300f000f1
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cfcc03c30cfcc33c33fe00ff8c3fef0ff80ff3
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 8559847237
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c0c0c30f0cc3c03f000c303003c33f0
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf0ff8ffe3fc43f233f83f3
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 8559847257
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f1c3c73f13c3303100c03303033331
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3c3f33fc8cfe3ffbc0f
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 8559847277
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcbc3ec3cbc3203c83f203c4f0cfc33c0c00c0c0c0c33032
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3333ccf3f3cfffef3f8ffef0cc3f3
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 8559847297
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf0cf0cff8f033303cff03200fcb330c000c0330c003c7303e
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 8559847337
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3ff83f3fc3c0f10fc8c0c00c000c3c30cfe
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 8559847377
noncomputable def c2191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc300f100c830c00c0c0cf030f0c
noncomputable def c2191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cf803ef3c83f2ffc8c3e
noncomputable def c2191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2191tll c2191tlr
noncomputable def c2191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fcccc33f3f8ffefffbc33
noncomputable def c2191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0fcfff3f03cccf
noncomputable def c2191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2191trl c2191trr
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2191t⟩
theorem c2191tll_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tll.values = true := by
  decide +kernel
theorem c2191tlr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tlr.values = true := by
  decide +kernel
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2191tll c2191tlr (by decide +kernel) c2191tll_closed c2191tlr_closed
theorem c2191trl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trl.values = true := by
  decide +kernel
theorem c2191trr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trr.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2191trl c2191trr (by decide +kernel) c2191trl_closed c2191trr_closed
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 8559847397
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fcc00ffc3c3f233f8f0c00c0c0c03c4ffe
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 8559847457
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0fcccfe3ffbc0fffc40f1f3c4f3c00c0c3cf0c43f2
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 8559847477
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fcbc32fcc8cf20cf0f3c00c033030f00f1
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0fffc8cfe3ffbf0f
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 8559847497
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfef0c83f2f0f8f3cfcf3c3c00c0c3c0cf00f1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03cccff3cc3f3fffbc3333ccff3
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 8559847537
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fcccfe3ffbc0f0fc40fc03c4c3c00c03f03cf03f2
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 8559847577
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f80f20fc8f3c00c003c30f00f1
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3ff83f3303cf0f
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 8559847597
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcffc3c3f3f03c0cf33f80f10fc8c3c00c03303cf0ffe
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 14959847237
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff3fe0cff8f3fe03fccf0f1fc3c7f00c000c3c030003c403f2
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 14959847277
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0fffc3cff0333c3cc0ff3fc0fbf03200fc800f1000c3f00cf00c833fe
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 14959847297
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ff3c3fc0ff3300cfc033303ff303200fcbf00c000c3300c003c433fe
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 14959847337
noncomputable def c2202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc03f20cff80ff33c033f00c000c0000c0c03000f1
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2202t⟩
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  decide +kernel
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 14959847377
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff0cffbf03303fcc03f23c0f800f1000c3f00cfc0cbf03e
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 14959847477
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff0cff80ff33c3fff032000c3f03c003c403f2
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 14959847497
noncomputable def c2205t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03303fccf0fffc0c803f2000c3f03c003c433fe
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2205t⟩
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  decide +kernel
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 14959847537
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0ff33c3fcf3ff03fc833fe003c40ff100fc83ffe
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 14959847597
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff0cff80ff3003c40030fc0f003f2
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 16239855217
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff3fe0cff8f3fe03fcff0f1fc03400f1000c3c0303c3c403f2
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 21359847237
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcbc3f200fc800f1c03c703f23cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcfff30ffcf3ff3fffcf0ff333fcff3feccff8f3fe03fcfcff3
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 21359847277
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf3303cc30f33c3cc30333c0cc000c000ccc033003cc
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f8c3f2f0fc8003e3c0c803f2fcf3000f1c03c703f2
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff333fcff3fe0c0cc0ff30cffb33fec03f8c0fef03f8f3fe
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0fffffcc303f0ffcf3ff33ffcf303f
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249843) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249843) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 21359847337
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3ff83f3fcfc0f10fc8ccc00c030c3f30cfe
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 21359847377
noncomputable def c2212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332ff300f1f0c83cc00c0cccf330fcc
noncomputable def c2212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3ef3c83f2ffcbc3e
noncomputable def c2212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2212tll c2212tlr
noncomputable def c2212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc33f3f8ffefffbf33
noncomputable def c2212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c2212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2212trl c2212trr
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212tll_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tll.values = true := by
  decide +kernel
theorem c2212tlr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tlr.values = true := by
  decide +kernel
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2212tll c2212tlr (by decide +kernel) c2212tll_closed c2212tlr_closed
theorem c2212trl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trl.values = true := by
  decide +kernel
theorem c2212trr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trr.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2212trl c2212trr (by decide +kernel) c2212trl_closed c2212trr_closed
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 21359847397
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcffe0fcc33f0fc80f10fc4ccc00c00f03f30cfe
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 21359847477
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f1f0c83f20ff0ffc00c0cfcf3f3ffc
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3ffc33f3f8ffefff83f3
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 21359847497
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffe0fcfc3f03c43f200c0cfc3ff0cfe
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 21359847537
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fcccfe3ffbc3f0fc4ffc03c4cfc00c03f00ff03f2
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 21359847577
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcffe0fcccff33f80f10fc83fc00c0cfc3ff03fe
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 21359847597
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffe0fcfcff0fc80f10fc4cfc00c03f03ff0cfe
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 886343257
noncomputable def c2219tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff300fccc3f30cfcc30f3033cc000c003ccc0f3333cc
noncomputable def c2219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fdcc0f4f03d003f700f13c0c7f031003c4303d
noncomputable def c2219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c2219tll c2219tlr
noncomputable def c2219trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe00fcb03f230fcb03fd0c3f730fd00ff4c3fd
noncomputable def c2219trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3fcccff30ffccf3fe3c3f833feccff80ff3
noncomputable def c2219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2219trl c2219trr
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2219t⟩
theorem c2219tll_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tll.values = true := by
  decide +kernel
theorem c2219tlr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tlr.values = true := by
  decide +kernel
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c2219tll c2219tlr (by decide +kernel) c2219tll_closed c2219tlr_closed
theorem c2219trl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trl.values = true := by
  decide +kernel
theorem c2219trr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trr.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2219trl c2219trr (by decide +kernel) c2219trl_closed c2219trr_closed
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 886263437
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4f3fcfcff00ffc3c3f3f0fc000c3f030fc0f033fc
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc33fe3cfcff3f3f03c803f2f0034f0cdfc337f0fe
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 886271437
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30ffb0fe33fb3fec0fbfcd0fc83cd3337ccd3f340fe
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 886295437
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f23f37fcd33f8ccdf337ffc0ff0ffc03c43cd
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 886303437
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc40f13ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbfcd03c8cfef337f0d333430d3037c0d3c34fcd
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 886311437
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f3fcf833e3cf8cfeff37ccd3f343f1fff00f133343f2
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 886343437
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfe3ff83f2f0f4cfdf3f4cfe
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 886375437
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffef3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 886383437
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ff8ffd33f7cfd0ff7ffd
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 886391437
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff83f20fc4cfdf3f4cfe
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 886255457
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ea60001837ba9800060d003a3bc6ba00e58ef1ae873963bc6ba00000003281739c3bc57500070ef15d4039c3bc57501dd0003994000000006035360000180000032e7a91cbd00039dc
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1dd00778ce0000329d20c0048065c9e000178d5dd4000006538272f401de3380e58077d45739601df5157a98003bb1039d78d5cb5ce75e3572deea6000eec400e8065d65
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1977833261) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771de201940018000), (unpackWindows 11 3 5 0x741dd397aeea6bd4dce701ce001ce72c0e58000), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1977833261) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 886263457
noncomputable def c2230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff03ffccfff0cffc03ff30ffcf3ff0f3fc0cff333fc30ff0003000ff303fcf0ff3f3fc
noncomputable def c2230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf34f0cd0c33730cdfc334c0cd30037c00dc03c40031c00c400f1c0037c0cd
noncomputable def c2230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2230tll c2230tlr
noncomputable def c2230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffb33fe3cffbf0fecc3f8f0fe0cffbc3f2c0fc8c3f2f03c800f2c03c8c0f200fc830fe
noncomputable def c2230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c2230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2230trl c2230trr
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2230t⟩
theorem c2230tll_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tll.values = true := by
  decide +kernel
theorem c2230tlr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tlr.values = true := by
  decide +kernel
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2230tll c2230tlr (by decide +kernel) c2230tll_closed c2230tlr_closed
theorem c2230trl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trl.values = true := by
  decide +kernel
theorem c2230trr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trr.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2230trl c2230trr (by decide +kernel) c2230trl_closed c2230trr_closed
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 886271457
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe3ffb0fe0fcb03e03f8cfe
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 886335457
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c3c30f0f03fc
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333fbcfe3ffbffd33f7cfd3ff43f2
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 886343457
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfe3ff83f23ff7ffd33f8cfd03c7c3dfff00300ff0ffcf0c7cfd
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 8566247497
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ef0c83f2fff03fc3ff00f133f0f3cfcf3c3c00c0c3c0cf3cfc
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fff3f03fccf0fcccf3f3cfffef3f8ffef0ccff3
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 889455457
noncomputable def c2235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff0c3fc03ff0c0fc000c0c030300f003fc
noncomputable def c2235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc40ff10ffc433f1003c430f1cc3c733f1
noncomputable def c2235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2235tll c2235tlr
noncomputable def c2235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc83fcdcff3733cd0c33730cd0cf340fcd
noncomputable def c2235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccffe0fff833fe303f803fe30ff80ffe
noncomputable def c2235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2235trl c2235trr
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2235t⟩
theorem c2235tll_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tll.values = true := by
  decide +kernel
theorem c2235tlr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tlr.values = true := by
  decide +kernel
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2235tll c2235tlr (by decide +kernel) c2235tll_closed c2235tlr_closed
theorem c2235trl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trl.values = true := by
  decide +kernel
theorem c2235trr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trr.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2235trl c2235trr (by decide +kernel) c2235trl_closed c2235trr_closed
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 889535237
noncomputable def c2236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c0cc000c3000c3033033cc
noncomputable def c2236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff43ffdcfff4cffdc03c40ffdc3ff7cffd
noncomputable def c2236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2236tll c2236tlr
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3feccff8f3fef0fc803f2c0fc8c3f20cff80ff3
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2236t⟩
theorem c2236tll_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tll.values = true := by
  decide +kernel
theorem c2236tlr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tlr.values = true := by
  decide +kernel
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2236tll c2236tlr (by decide +kernel) c2236tll_closed c2236tlr_closed
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 889535277
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3fe3ff8cfec0fb0fe0ff83fd0fc4ff103c40303330fcc33c43f2
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 889535457
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333fbcfe3ffbffdf3f43fd3ff43f2
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 889543217
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333fbffd0fcbcfe0ff4cfdf3f40f100c3c31f0f4ffd
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 14975847297
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ff03ffc33fe300cc0ff3003c73032000c3300c0cf3003f2
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 2) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 14975847497
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fc0ffffc0cc0ff33c3fff03200fc833fc000c3f03c003c433fe
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 2179047237
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb3cc03c70f103330cc00c000cc0303cc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3fcfff3ffc83f3cfccccf
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 2179055257
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf340f200340f1c3c40cdcf330cc0f3300c00c000c0330031
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 2179063257
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f203370f100343cd00c43cccf300cc00c300cc3300f1
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 2179079257
noncomputable def c2245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43cccf300cc00c000cc0330cc
noncomputable def c2245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fc83cdc3c400d03340f2
noncomputable def c2245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2245tll c2245tlr
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccf033cccf0f3fff3cfccff3f0cfff200ccc330fcc00f
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2245t⟩
theorem c2245tll_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tll.values = true := by
  decide +kernel
theorem c2245tlr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tlr.values = true := by
  decide +kernel
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2245tll c2245tlr (by decide +kernel) c2245tll_closed c2245tlr_closed
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 2179103257
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310f333cc00c40cc00c300ccc330cc
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3430d03343f1ccc40f1c3c400d
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2c3c8cf2f3cb3f2
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 2179119257
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3f30333c0cff033c003403f2000c0c0cc003c4c033
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 2179135257
noncomputable def c2248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc330ccc0f30c0c00c0c30c0300cc
noncomputable def c2248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f70f100c703103c403d
noncomputable def c2248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2248tll c2248tlr
noncomputable def c2248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c2248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2248trl c2248trr
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tll_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tll.values = true := by
  decide +kernel
theorem c2248tlr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tlr.values = true := by
  decide +kernel
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2248tll c2248tlr (by decide +kernel) c2248tll_closed c2248tlr_closed
theorem c2248trl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trl.values = true := by
  decide +kernel
theorem c2248trr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trr.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2248trl c2248trr (by decide +kernel) c2248trl_closed c2248trr_closed
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 2179151257
noncomputable def c2249tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1c00f40031c00c400f1f0030c0cc000c0000c30033c0cc
noncomputable def c2249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fccc3f2f0fc803f3f03c803f2003cb00f2303cb03f2
noncomputable def c2249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2249tll c2249tlr
noncomputable def c2249trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff33ffcccff3f3fcc3ff3fcfcc0ff30cfcf33f33cfcf0ff3
noncomputable def c2249trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcc33cf0cf0033f00cf0c33ff0cf
noncomputable def c2249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c2249trl c2249trr
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2249t⟩
theorem c2249tll_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tll.values = true := by
  decide +kernel
theorem c2249tlr_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tlr.values = true := by
  decide +kernel
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2249tll c2249tlr (by decide +kernel) c2249tll_closed c2249tlr_closed
theorem c2249trl_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249trl.values = true := by
  decide +kernel
theorem c2249trr_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249trr.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c2249trl c2249trr (by decide +kernel) c2249trl_closed c2249trr_closed
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 2179159257
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033c0fc8c3f2f0fcb00f1c00f7c0cc000c0c0cc003c403f2
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffffcc33cfccf3c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 2179183257
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf203f43fdcfc70f10fc403d00c43cccf300cc00c300cc3300f1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 2179191257
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f203f70f100f43fd00c43cccf300cc00c300cc3300f1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 2198247277
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c03ce03fcf0c0e00fcb000ec3c3830f13333000f103cc00030300c0cc30303300cf1
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 2230247277
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc4c3cc33f3000f103fc0cff0000c0c0f030fc0c0cc
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f0ffe03fcc33cfc03fb03fe00fc80ff2c00f80ffe
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 2233447277
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff100fc8c3f1303c403f103fc40fcc33f3003cc000c0c0cc30f3000f1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0ff303ffb0ffe0cf3f00fe00ffb003e03fc83ff2003fb03fe
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 2179047297
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8033cfcb0f10fc8ff2cf330cc0f3300c00c000c03300f1
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3003f3f3f0cc3f33fcc0cf
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 2179055337
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03373cc03c43f2cc3300c0c30f3000c0c3000330cc
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 2179063337
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331c3333cc00c700c00c0c303cc330c
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fc83f3333c0cd0fc400d0c340f2
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 2179079337
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc0fc300ccc30f3000c0c300cc00f0
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf003c30f333c3f203c43f103343f3
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 2179095337
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc80f103343f3c33300ccc3033000c0c303cc33cc
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 2179103337
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03c80f103343f2cf3330cc330f3000c0c30c030331
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 2179135337
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c0fdcf300f10fc8f0c303330c003003030c0f30c0330cc
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 2179175337
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03f40f10fc43f2c33300ccc30f3000c0c300fc33cc
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 2179183337
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83f103f43f3cf3330cc330f3000c0c30c0300f1
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 2179191337
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c40fd0fcf30cc330f3000c0c30c0333cc
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 2179199337
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c40fd0fcf30cc330f3000c0c30c0333cc
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 2198247357
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03380f10fc83f330c70cccf3300c00c0330cc30f31
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 2201447357
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc80f103c80ce0cc73cc30c730c00c300cc330f31
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 2230247357
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc80f10fc40fe30c70cccf3300c00c03f0cc30f31
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 2233447357
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03f83f10fc83f33cc73cc30c730c00c300cc3300f1
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 2198247377
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc03c730cc03030cc3330f0cfc033000c3030ccc000c
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20f38c323fc40323cc80f3
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 2201447377
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1cf3330cc330331c0333f0003333000c3030c3c030c
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20f38f3200c8c3203c80f3
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 2230247377
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1c33030ccc333cc00303f0cfc333000c3030c3c300c
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20ff8c323fc40323cc80f3
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 2233447377
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c70cc0c3330ccf333f0003333000c3030c3c300c
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20ff8c323fc40323cc80f3
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 2198247397
noncomputable def c2275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ccfc300c0c3333000c30300cc30f0
noncomputable def c2275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c4ff1ffc40f1fc330cccf30cf1
noncomputable def c2275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2275tll c2275tlr
noncomputable def c2275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ccff33f3ccc333f3bfce00cfc33
noncomputable def c2275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f003cc0ff03cccf
noncomputable def c2275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2275trl c2275trr
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275tll_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tll.values = true := by
  decide +kernel
theorem c2275tlr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tlr.values = true := by
  decide +kernel
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2275tll c2275tlr (by decide +kernel) c2275tll_closed c2275tlr_closed
theorem c2275trl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trl.values = true := by
  decide +kernel
theorem c2275trr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trr.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2275trl c2275trr (by decide +kernel) c2275trl_closed c2275trr_closed
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2276M : Machine 4 := unpackMachine4 2230247397
noncomputable def c2276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3300cc3303ccc3c03f000c303003c33f0
noncomputable def c2276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe3fc7ff10fcbcf1ff300f133c43f1
noncomputable def c2276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2276tll c2276tlr
noncomputable def c2276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccccf3f3cc333fff8c33f0ccf33
noncomputable def c2276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffcfc0f0c3ff0f
noncomputable def c2276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2276trl c2276trr
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tll_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tll.values = true := by
  decide +kernel
theorem c2276tlr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tlr.values = true := by
  decide +kernel
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2276tll c2276tlr (by decide +kernel) c2276tll_closed c2276tlr_closed
theorem c2276trl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276trl.values = true := by
  decide +kernel
theorem c2276trr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276trr.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2276trl c2276trr (by decide +kernel) c2276trl_closed c2276trr_closed
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 2179055437
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f003c00c0c30f0c303c
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c73fc33f3cfc0ff0ffc
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2c334ccdf3373f2
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 2179063437
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f303c00c0c30f0c0c3c
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10037ffc0ff33fc3ff0031
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f2c334ccdf3370f2
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 2179079437
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f303c00c0c30f0c0c3c
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffc0ff33fc3ff00f1
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccff2f3343f2cfcbff2
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf003f00f333c3cf
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 2179095437
noncomputable def c2280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f300fcc33f3000cc03330000c0f030fc0c33330
noncomputable def c2280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ff3c033f0ccfc33cf03c3c3f0f00f3c0fcf0
noncomputable def c2280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c2280tlll c2280tllr
noncomputable def c2280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c3c0f3f03c00cf3fff00ffc33ff03ffc3303c
noncomputable def c2280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c0fcf33f3c3fcf00f3ccccf0f33cfccf0cf3c
noncomputable def c2280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2280tlrl c2280tlrr
noncomputable def c2280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2280tll c2280tlr
noncomputable def c2280trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fc3f3f3fcfc30ff0ccfccc3f0f0fcfc3f33cfc
noncomputable def c2280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd003c40cf10c334fffcfcff0cffccfff3fffc
noncomputable def c2280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c2280trll c2280trlr
noncomputable def c2280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3403cdfc3340ccd33334c3cd
noncomputable def c2280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00fc80ff30cf3cffcd33f343fcdcff37ffcd
noncomputable def c2280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2280trrl c2280trrr
noncomputable def c2280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2280trl c2280trr
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c2280t⟩
theorem c2280tlll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlll.values = true := by
  decide +kernel
theorem c2280tllr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tllr.values = true := by
  decide +kernel
theorem c2280tll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c2280tlll c2280tllr (by decide +kernel) c2280tlll_closed c2280tllr_closed
theorem c2280tlrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrl.values = true := by
  decide +kernel
theorem c2280tlrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrr.values = true := by
  decide +kernel
theorem c2280tlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2280tlrl c2280tlrr (by decide +kernel) c2280tlrl_closed c2280tlrr_closed
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2280tll c2280tlr (by decide +kernel) c2280tll_closed c2280tlr_closed
theorem c2280trll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trll.values = true := by
  decide +kernel
theorem c2280trlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trlr.values = true := by
  decide +kernel
theorem c2280trl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c2280trll c2280trlr (by decide +kernel) c2280trll_closed c2280trlr_closed
theorem c2280trrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrl.values = true := by
  decide +kernel
theorem c2280trrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrr.values = true := by
  decide +kernel
theorem c2280trr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2280trrl c2280trrr (by decide +kernel) c2280trrl_closed c2280trrr_closed
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2280trl c2280trr (by decide +kernel) c2280trl_closed c2280trr_closed
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 2179135437
noncomputable def c2281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f303c00c0c30f0c0c3c
noncomputable def c2281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ffcf3f03fccff3ffc
noncomputable def c2281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2281tll c2281tlr
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfffccccf0f3f3f3ffc83f3cfc8cfdf3f43f23fc8ff3
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2281t⟩
theorem c2281tll_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tll.values = true := by
  decide +kernel
theorem c2281tlr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tlr.values = true := by
  decide +kernel
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2281tll c2281tlr (by decide +kernel) c2281tll_closed c2281tlr_closed
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 2179175437
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f003fc0c3f330fc3c3f0f03cfc0f3f030000c0f030cc0f0c0fc
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33cf3c3f7f0fd00fc800f10c3f4f3fc0cff333fcfcff330fd
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 2179199437
noncomputable def c2283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f303c00c0c30f0c0c3c
noncomputable def c2283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ffcf3f03fccff3ffc
noncomputable def c2283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2283tll c2283tlr
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfffccccf0f3f3f3ffc83f3cfc8cfdf3f43f23fc8ff3
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2283t⟩
theorem c2283tll_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tll.values = true := by
  decide +kernel
theorem c2283tlr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tlr.values = true := by
  decide +kernel
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2283tll c2283tlr (by decide +kernel) c2283tll_closed c2283tlr_closed
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 2179063457
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb30f2cc03430f200fcb00f1300c400f1303f00030003f300fcf03f0300d
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffffcf3ff33ffcfcff3c3fcccff30ffcc03cf
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 2179079457
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3f30333c0cff033cc03403f2000c0c0fc003c4c033
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 2179119457
noncomputable def c2286tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fcc0fc00ff0c3fc300f0000c30030003c003f0
noncomputable def c2286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff100fc4c3f103fc400f130ff00ffc33ff0c0f1
noncomputable def c2286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2286tll c2286tlr
noncomputable def c2286trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2cff3403f20cfcb33cd0c33730cd0cf343fcd
noncomputable def c2286trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf33c3c33cf03f3cc30f03fccc00f00c3c0f0f
noncomputable def c2286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2286trl c2286trr
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2286t⟩
theorem c2286tll_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tll.values = true := by
  decide +kernel
theorem c2286tlr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tlr.values = true := by
  decide +kernel
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2286tll c2286tlr (by decide +kernel) c2286tll_closed c2286tlr_closed
theorem c2286trl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trl.values = true := by
  decide +kernel
theorem c2286trr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trr.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2286trl c2286trr (by decide +kernel) c2286trl_closed c2286trr_closed
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 2179159457
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c0cff03303fcf303d000c0c0fc003c403f2
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 2179175457
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33cf00fc80ff3003c40030303f3303d
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 2185447477
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03bc3f20c03b03f2cc3c803f230fcb00f1300c400f1303f00030003f300fcf03f030f2
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffffcf3ff33ffcfcff3c3fcccff30ffcc03cf
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 2198247477
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8c3203c70f133c83fc03f30fc0cf003000f303cccf33fc
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfffcf3f33fccfce3038cce0fcc0cf
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 2230247477
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fcb0f130cb3f2cff30fc0ff303c00c003c03f00f1
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033cff3ffcc3f333f8ffecfcf0cf
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 2233447497
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc80ff20ffc730f103fc73ff1003c4c3fc33ff0c03c000c0c030303f030f1
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cfcc03f30cfccf3cf033fc0cccffe30ff80ffecc0cc0ff3
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 2179055537
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c3cd03c43f10fc83fc03f30fc3fc003033c03f0c0f33fc
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 2179063537
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c0f203343cd0fc80f1cff0031c0f003033c0ff0c3f000d
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 2179079537
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fc0fc0ff000c00f033c003c
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3f203c43f10f343f3
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 2179095537
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc80f10f343f3c3f303cccf0cf000c03303fc33fc
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 2179103537
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03c80f10f343f2cff333cc3f0ff000c0cf0c0f0331
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 2179119537
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4cffcf3ff0c3fc303f3c0fcf0ff0fff003fc03ff00cfc000303c3c003f03cfc3c03c
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3cf3c3fcf3c33c3ff303c3c33cf0cfcc0ff203ccc3fcd0cf340fcd00fc80ff3
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 2179135537
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff30fc33f0ff000c0cf00fc303c
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c3fd3ff00f10fc43f2
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 2179159537
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43f20fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 2179175537
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83f10ff43f3cff303cc3f03f000c0cf03fc00f1
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 2179183537
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f20fc43fd0fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 2179191537
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43f20fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 2179199537
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43f20fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 2198247557
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f38ff10fc83f303c70fccff303c00c0330ccf0cf1
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 2201447557
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc8ff103c83ce03c73fc0cc733c00c303cc3f0cf1
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 2230247557
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0ff8ff10fc83f333c73fc03c703c00c03f0c3f03f1
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 2233447557
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3fe3fc43f20fcc0f133c70fc00c303ccff03f1
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 2179047577
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf0fcc3f23fc8ccf03c43fccff00fc00c303cc3f0cf2
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 2198247597
noncomputable def c2310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccfc003cc0f333000c30300cc30f0
noncomputable def c2310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc73fc3cf3f3cc3f00f1
noncomputable def c2310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2310tll c2310tlr
noncomputable def c2310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30f38fceff38cf3
noncomputable def c2310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cff03cf0ffc3cccf
noncomputable def c2310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2310trl c2310trr
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2310t⟩
theorem c2310tll_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tll.values = true := by
  decide +kernel
theorem c2310tlr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tlr.values = true := by
  decide +kernel
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2310tll c2310tlr (by decide +kernel) c2310tll_closed c2310tlr_closed
theorem c2310trl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trl.values = true := by
  decide +kernel
theorem c2310trr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trr.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2310trl c2310trr (by decide +kernel) c2310trl_closed c2310trr_closed
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 2230247597
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4ffcfff0cf10ff00fcc3f03f000c3030c0f33fc
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcfffe0ff8ffe33cfff3
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 3459055237
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf343f203370cd0f340f1c3c40cc00c000c0f3300d
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3cff3ffcc3f33fcbff2cfccccf
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 3459055257
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf340f2c33700d03343cdc3c403103c40cc00c000c0f3000d
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 3459055277
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdc03c400cdc0334c031000c0000cc003000f1
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3f2f0fc803f2000c830f2cc3cb03f2
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc3cf00f3f03cf30f3c33cf
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 3459055297
noncomputable def c2315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c43cc00c000c0330031
noncomputable def c2315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fcb3cd03370cd0f340f2
noncomputable def c2315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2315tll c2315tlr
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccf033cccf0f3fff3cfccff3f0cfff200ccc330fcc00f
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2315t⟩
theorem c2315tll_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tll.values = true := by
  decide +kernel
theorem c2315tlr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tlr.values = true := by
  decide +kernel
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2315tll c2315tlr (by decide +kernel) c2315tll_closed c2315tlr_closed
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 3459055357
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310fc000c00c033003c030c
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc03730d03343f1ccc40f1c3c73f1
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf2cf340f2c3cbcf2
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 3459055377
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f10f33031ccc400c0c300f000c03300fc00cc
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb3cd00cb03203370cdcfc700dcc343cd
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf33fcbff2f3c83f2cfc80f3
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3c3ff0fffccc0ff03cccf
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 3459055397
noncomputable def c2318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1c0343cc00c000c0333031
noncomputable def c2318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf20f373cd33c83f2
noncomputable def c2318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2318tll c2318tlr
noncomputable def c2318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcccf30fcc333c0ccc33f0cf333
noncomputable def c2318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccfffcfc0f333c3cf
noncomputable def c2318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2318trl c2318trr
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2318t⟩
theorem c2318tll_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tll.values = true := by
  decide +kernel
theorem c2318tlr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tlr.values = true := by
  decide +kernel
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2318tll c2318tlr (by decide +kernel) c2318tll_closed c2318tlr_closed
theorem c2318trl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318trl.values = true := by
  decide +kernel
theorem c2318trr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318trr.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2318trl c2318trr (by decide +kernel) c2318trl_closed c2318trr_closed
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 3459055437
noncomputable def c2319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f3c3c03f003c00c0c30f0c303c
noncomputable def c2319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700d03340f10ff0ffcfff30f1
noncomputable def c2319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2319tll c2319tlr
noncomputable def c2319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2f3343cdcf373f2
noncomputable def c2319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2319trl c2319trr
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2319t⟩
theorem c2319tll_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tll.values = true := by
  decide +kernel
theorem c2319tlr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tlr.values = true := by
  decide +kernel
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2319tll c2319tlr (by decide +kernel) c2319tll_closed c2319tlr_closed
theorem c2319trl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319trl.values = true := by
  decide +kernel
theorem c2319trr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319trr.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2319trl c2319trr (by decide +kernel) c2319trl_closed c2319trr_closed
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 3459055477
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f203fcf03f20c0c803f230fc8000d3033400f1000c3003cc03c7c0cd
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cfc033c33cfccf3cfff3fffcc3ff333fcfcff3cffcc00cf
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 3459055497
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf20f340cdc3373cdc3c703103c40fc00c003c0ff300d
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33cc0f333c3cf3fcc3f3cfccc333fcbff2f0cfff3
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 3459055557
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf340cdcfc700dc3340f1c3c40fc00c003c0ff03f1
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 3459055577
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c83cd03370cdcf340f1c3c40fc00c003c0ff300d
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 3459055597
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf20f340cdc3373cdc3c703103c40fc00c003c0ff300d
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33cc0f333c3cf3fcc3f3cfcc0f33fcbff2c3cfff3
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 3462271217
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000e03fcf03f230fcbc3f230337c0cd000c000f1c03c403f2
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcffccfff333fcfcff30ffcffff3
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 3478271217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c03ce03fcf0c0e00fcb000ec3c38c0cd0c3c40cf103cc00030300c0cc30003c4cccd
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 3494271217
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f2000fb03f2f033403f230fc800cdc033400f1000c03030c03c4c0cd
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffffcc33cfccf3c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 3510271217
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd30f3433f103fc43ff103fc0cff0000c0c0f030fc000f1
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f0ffe03fcc33cfc03fb03fe00fc80ff2c00f80ffe
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 3459095217
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcb0cdcf343f3cc340f1c03433000c0c303cc00cd
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 3478303217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf033b3cd0fc83f3cc340f1c034c3100c03303cc70cd
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 3510303217
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fcb0cdcf340fec0340f10fc4c3100c03f03cc730d
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 3459135277
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f33cf03fcc30f3cc3ccf00f3c3c8c0fd300cbc031000c3300c003c403f2
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 3459135337
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33cf003f4c0fd00fc8300ccc030000c000c030303003000f1
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 3459135477
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33c33cf00fc80ff30c33cc03d303f7303c000c33030003c4f032
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 3459135537
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc30ff033fcccff3303c303f00ff0000c033f00ffc330fc
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf00fc80ff203fccc3fd03ff40ff1cfff000f1303f4cffd
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 3494351217
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cffc0f80ff3cc0fbf0fd00fc8f03ecc3f4c0fd0c3f7f030000c0f030003c4f0fd
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 3459175217
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83fdcff43f3c0f40f10fc43f000c0cf03fc30fd
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 3478383217
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f3b3fd0fc83f3ccf4ff1c0f40f100c033033c70fd
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 3510383217
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0ffb3fd0fc83f3c0f43f13fc40f100c03f033c70fd
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 4742247337
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccc3033030c003300330000c0c030330c3000c
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c03ce03fccc0ce0c3c40cf100fc8ccce
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 4742247457
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ce3033bc3f2c0fc8c3f20033800f1c03c7003c000c0003c0c0c403f2
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffffcc33cfccf3c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 4742247537
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff000f100ff303fc03ff0cff0c00f0c3f0000c0c0f003fc300fc
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0fce33f380ff303fc8c0ce03fc43ff100fc8c3ce
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 4745455217
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce03fccc3f2f0fc8c0cec003403f2000c000f1c03c703f2
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcffccfff333fcfcff30ffcffff3
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 4745495217
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0d0c3c40cf1c00340330000c0c030330c000f1
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c03ce03fccc0ce003340ccd00fc8ccce
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 4745575217
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f403fd03fc43ff1c00f4cff0003c4c3f0000c0c0f003fc033f1
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0fce33f380ff303fc8c0ce03ff70ffd00fc8c3ce
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 4758263217
noncomputable def c2346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c43f1003403100c0c303cc0331
noncomputable def c2346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcf383f3333f30e03c83f2c03b0ce
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  decide +kernel
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 4758271217
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33830ecc3b3ce00380cd0fc8f3000c0c3003c700e
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 4758279217
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00e3033800f2300cbc03200fc800cd033343330000c03030003c40032
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c33cf3c03ff00f00c3c0ff30003ff0f30c3ccf0f300fcc300f
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 4758295217
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcf3b30ec3383f30fc80f1033433000c0c303cc300e
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 4758303217
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33b00ecc3b3ce03c80f10334f3000c0c300cc43f2
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 4758311217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c803f2033340332303c83330003c40c30000c0f0303f0c030cd
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33c33cf03fcc330f3c33cccce033cfc30ef3038030e3033833f3
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 4758319217
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0383f2cfc80f2c0cb332c3c8ccd03c40cd3cc003030c3c30fcc3ccd
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333fff30fccff333cf0cecf38333f3cfc0f
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 4758359217
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300e0fcb3f2cccbcfdc0cb0f203f7f3003c7c3000c0c303cc0cfd
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccfffcc3f33fcccf3c33b3cef3ccc0f
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 4758375217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33b00ecc3b3ce03f40f10fc4f3000c0c300fc03f2
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 4758383217
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcf3b30ec3383f30fc83f103f4f3000c0c3003c700e
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 4758391217
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3cecc3b0ce0fcc0fd0fc8f3000c0c3003c700e
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 4758399217
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3cecc3b0ce0fcc0fd0fc8f3000c0c3003c700e
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 4761447217
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33b30e033b3ce0fc80f103c833100c0c313cc700e
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 4774247237
noncomputable def c2359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c730cc003c700f130033300c000c30030300c030cc
noncomputable def c2359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fef03fb33f23cfcbf3f230fcbc3f2cc3c403f2c0fc833f2
noncomputable def c2359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2359tll c2359tlr
noncomputable def c2359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3c0ff8c3fef0ff8cff3
noncomputable def c2359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfccf3cf3cffcf3ccfcf
noncomputable def c2359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13263) c2359trl c2359trr
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2359t⟩
theorem c2359tll_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tll.values = true := by
  decide +kernel
theorem c2359tlr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tlr.values = true := by
  decide +kernel
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2359tll c2359tlr (by decide +kernel) c2359tll_closed c2359tlr_closed
theorem c2359trl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359trl.values = true := by
  decide +kernel
theorem c2359trr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359trr.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13263) c2359trl c2359trr (by decide +kernel) c2359trl_closed c2359trr_closed
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 4774247257
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fb00fe303fbc3f2c0fc8c3f2003fb30f2c03c430f2300c400300c033300c003c403f2
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffffcf3ff33ffcfcff3c3fcccff30ffcc03cf
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 4774247277
noncomputable def c2361t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3c03ff00ffc3cf30f33c3cc0ff3303fbc03200fc800f1000c3300c300c830f3
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2361t⟩
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  decide +kernel
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 4774247297
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3f30333c0cff03300fc8c0fe000c3300c003c4c033
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 4774247397
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f00c803f2303fb0032000c3300c003c4c032
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfcc03cf00ffc03c0ff3cc3ccf0f3fc3ccc00f
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 4774247457
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cffc3f80ff3cc3f8c0fe0c3f8f0fe003c4f031fc0c4f03c000c3303cfc0f003f2
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 4774247497
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c0cff03303fcc03f2000c3303c003c4c0fe
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 4774247577
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33cf303f80ff3003c40030cc0f003f2
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 4790263217
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0fe0fcb03ecff83cd00340cd00c403033c0ff003c40f2
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 4790271217
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c3fe03fb0fecff83f20fc43cd3fc003033c03f003c703e
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 4790279217
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83f10f343f20fc0ff000c00f033c00f1
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3f3fe03fb0fe0ff83f3
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 4790295217
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb33ec3f83f30fc80f10f34cf000c03303fc303e
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 4790303217
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc3fb03eccfb3fe03c80f10f34ff000c0cf00cc43f2
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 4790311217
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf80ff233fc803f20ff340f3230fc803f13ffc000f13cfc00030033c033f00ffc00fcd
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3cf3c3fcf0fc3c0ff30ffcc33cff3ffbc3fe33ffbccfef03f8ccfe30ff80cf3
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 4790319217
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303e0fcb3f203cbfcdc0cb0f20f37ff003c7cf000c0cf03fc0fcd
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3c30f3c3cccfffcc3f33fcccf3cff8333f3cfc0f
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 4790359217
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 4790375217
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb03ec3f83f30ff40f10fc43f000c0cf03fc03f2
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 4790383217
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec0fb0fe0fcc3f10ff4ff000c0cf003c43f2
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 4790391217
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 4790399217
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 4793447217
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec3f83fe0fccff10fc8cf100c00f10fc703e
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 8579047397
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3303c43f200cc30c3c30c0c00c000cf033f0c
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c00f303c3f3fccfcf3ffcfc0f
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 8579119437
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f34f3c30f033c03c7cf03fc3f3000c3c3033c3ff0
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cff3f03ccf30fc83330fcc30f
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 8607847457
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23338ff133c7cf1ffc7c31fcc433c00c0c3c3cf00f1
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cff3f03ccf33f383330fcc30f
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 8620647457
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf13fc7ff1fcf00f100c033c3cf0cf1
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3333fccf0ff8ffef0f8cfef3fbffe
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 9859119217
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cc0f23c37f0d0fc8c0df0340f100c0031003430d
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fff3003fcf33ccff330fccc0f
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 9859135237
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf30c0ccf033033cc3cfc3f3f0000c033f0ccfc3000c
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3d03ff43f3dcfcf4ff3dc3cf4cf3d003c700f103cf7cf3d
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f203fcc03f2c0fc8c3f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcffccfff333fcfcff30ffcffff3
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 14979047237
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f2c03c7f3cc003c7c0f1fc333c0cc3c333000c000c30030f0030f3cc
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0ffff33fffcfff3ffffffcfcff33ffcc0ff33cfcbf3f2c3fcc33ff
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 14979055257
noncomputable def c2387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c000cf030ccc
noncomputable def c2387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400dc0c40f1c3c700d
noncomputable def c2387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2387tll c2387tlr
noncomputable def c2387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c2387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c2387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2387trl c2387trr
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2387t⟩
theorem c2387tll_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tll.values = true := by
  decide +kernel
theorem c2387tlr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tlr.values = true := by
  decide +kernel
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2387tll c2387tlr (by decide +kernel) c2387tll_closed c2387tlr_closed
theorem c2387trl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trl.values = true := by
  decide +kernel
theorem c2387trr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trr.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2387trl c2387trr (by decide +kernel) c2387trl_closed c2387trr_closed
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2388M : Machine 4 := unpackMachine4 14979095257
noncomputable def c2388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cfcc3c0c0c3033000c0c30f0c0f30
noncomputable def c2388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c733103c7fcc3333ccc3f33031
noncomputable def c2388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2388tll c2388tlr
noncomputable def c2388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdcf340cdcfc700dcc370cd
noncomputable def c2388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f30fc8ff2ffc8cff
noncomputable def c2388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2388trl c2388trr
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388tll_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tll.values = true := by
  decide +kernel
theorem c2388tlr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tlr.values = true := by
  decide +kernel
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2388tll c2388tlr (by decide +kernel) c2388tll_closed c2388tlr_closed
theorem c2388trl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388trl.values = true := by
  decide +kernel
theorem c2388trr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388trr.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2388trl c2388trr (by decide +kernel) c2388trl_closed c2388trr_closed
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 14979111257
noncomputable def c2389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330f0c00c0c0cf033f0c
noncomputable def c2389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700dcc370f1c0c733103c73f1
noncomputable def c2389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2389tll c2389tlr
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcc0fff3fcff2f3c83f2fcc8c32f0c8f3233cbff2
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tll_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tll.values = true := by
  decide +kernel
theorem c2389tlr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tlr.values = true := by
  decide +kernel
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2389tll c2389tlr (by decide +kernel) c2389tll_closed c2389tlr_closed
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 14979151257
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c800f1300f7c03dcc330f0cc000c3300c0c330c031
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00ffcc3fff0ffcc0ffcc3c803f203fcfc0ff
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 14979175257
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1c0c40f13f33ccc0f33fccf030ff0ffc3cf000c0cf00fc0ccc
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc3f20fcc3ff33c8ffdfff43fd03f70fdcff7cf2
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 14979191257
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703103c703df330fcc00c3c0c3333fcc
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff3fcbff233cbcf20fc83f3
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 14991847277
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cf03f2f0fcbc00e003c700f1000c0f0ccfc33003f2
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffffff30cfff33ffc3fcfcff33c0cff03303fccfff3
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 15007847277
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c0cff03303fcc03f2000c0f0cc003c7c00e
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 15023847277
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf033fc0cc0ff300fcbc03e000c0f0cc003c73033
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 15036647277
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffc03e03fccf0f2000c0f0cc003c403f2
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 14979095297
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62a01cf4d718a8073d350000000ca0718c0e7ac54c55a000e7a13780003d35003039eb15000069fac24026e01e9f03156800050c00000000602f068000180026e000e05018c0e7ac54
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18c0073aebc63001cebaf18a80036cf00120196e7c18a807a6bf00303d3ebaead500004830000329d20d494800048300000194e0929480004836a92000120d378000068f
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1224015197) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d00731e9e01940018000), (unpackWindows 14 3 5 0x318c0318003004df18a83154de18ab6ad53549525294a40048000), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1224015197) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 14979175297
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x123cbf35409a80797c00000000ca053580003cb5026a000e05000065f9b2400000000602b0680001809aa60001430169807953c
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb0f2f9e74d600001a3c0048065a9fb4d4000e79d53500004834a52000120d49480004839a92000120c0000ca7483
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e5e01940018000), (unpackWindows 12 3 5 0x2c04d4169cd534d6169a95354d49525294a40048000), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 14979191297
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203f40f1c3c70fd3f30cccf330c0c00c0c30f033fcc
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfc33c0ccc330fcf03f
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 14979047337
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2ff300f10fccf0cfc30c0c00c000cf033ccc
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 14979095357
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8c0d3c343f200c7cccff33c0c00c000cfc300f1
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 14979103357
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8c0d3c343f203c7fcc00c7f0c00c3c0cf33000d
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 14979151357
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83f33cf40f130f7ccc00c3c0cff33c32
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 14979175357
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8c3d3cf43f20cc7cccff33f0c00c3c0c03300f1
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 14979183357
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8f3d03f43f30fc7fcc03c7f0c00c3c0cf330c3d
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 14985447377
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f1f330fcc00c3c0c3333fcc
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff303830e33c83f23fc8f0e
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 15020647377
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f83f3f3c80f1f0cbccc00c3c0cff303f2
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 15036647377
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0fe30f8f3e0fcffcc03c7f0c00c3c0cf3303f2
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 14979095397
noncomputable def c2409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c2409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337fcc3c33f0cf3300f1
noncomputable def c2409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2409tll c2409tlr
noncomputable def c2409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccfcf30fcfc330fc803330ccf33
noncomputable def c2409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2409trl c2409trr
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2409t⟩
theorem c2409tll_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tll.values = true := by
  decide +kernel
theorem c2409tlr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tlr.values = true := by
  decide +kernel
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2409tll c2409tlr (by decide +kernel) c2409tll_closed c2409tlr_closed
theorem c2409trl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409trl.values = true := by
  decide +kernel
theorem c2409trr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409trr.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2409trl c2409trr (by decide +kernel) c2409trl_closed c2409trr_closed
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 14979103397
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff03c83f20c34ccd3f343f3
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 14979175397
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43f133f7fcc0f30fcc03c7c0c3fc3ff0f3c0030f0c0cf00fc3ccc
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3f0fccff30cccffdfff43f233cfc3f
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 14979183397
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7ff000c3c30f3c3c0c
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3f30ff4ffd0fc8c3f
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 14979095437
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffffcd0fc83f3f3343cdfff00f13334fcd
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 14979103437
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3034031f3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03c83f20fcfccd3f37f0d0c34f0d3337fcd
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 14979175437
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 14979183437
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333ffffd0ff4ffd0fc8cfd03c43f1f3f0030f0c3c3cfff3cfd
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 14979063457
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc0ff3fc3c803f20cffc00f1fc037f0fc000c0f0fcf00c4f0f2
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 14979079457
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff033fc03403f2000c0f0fc003c7c033
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 14979119457
noncomputable def c2419tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x13b002b5af0026ff00015af00001b002b5af0026efad6b55d4026ef002b55d4026ef056b55d40013f00015af04ddf1ad6b5ab04ddf1002b5ab04ddf1056b5ab00273100000ab0000000000018000139000039944ddf100000ab04ddf100015ab0026ef000155d4
noncomputable def c2419tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x4ddeb00015655026efad6b5e454ddeb00000655026ef002b5e45026ef00015e450013900015e45026ef056b5e4500000000032810013bad6b5af0026ffad6b5af0026ff056b5af00001b056b5af00013b056b5af00001bad6b5af0027330000060d
noncomputable def c2419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42876661357296) c2419tll c2419tlr
noncomputable def c2419trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xad6bcda70000900065c9f00000056bcda70000000ca748300137ad6b5e7d000000006538200000ad6bc48300137002b5e7d00009ad6b5e6d00009002b5e7d00009056b5e6d4ddeb056b56554ddebad6b565500000056b5e6d00000ad6b5e6d00137056b5e7d
noncomputable def c2419trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x9ad6b5bf300009002bcfe700009056b5bf300009056bcddf00137056b57d700137ad6b57d700009ad6bcddf001390000c8cf00137056bcfbf00137ad6bcfbf026efad6ac8af026ef002ac8af026ef056ac8af00137002bcfbf00137002b57d7
noncomputable def c2419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42807939090607) c2419trl c2419trr
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1369901296735829) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xad6b5056b5002b500015000650000300000), (unpackWindows 5 4 5 0x13900137026ef0000900000), c2419t⟩
theorem c2419tll_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tll.values = true := by
  decide +kernel
theorem c2419tlr_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tlr.values = true := by
  decide +kernel
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42876661357296) c2419tll c2419tlr (by decide +kernel) c2419tll_closed c2419tlr_closed
theorem c2419trl_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419trl.values = true := by
  decide +kernel
theorem c2419trr_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419trr.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42807939090607) c2419trl c2419trr (by decide +kernel) c2419trl_closed c2419trr_closed
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1369901296735829) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 14979159457
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fcff03d000c0f0fc003c403f2
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 14979175457
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33ff00fc80ff3003c400303c3f3f03d
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 14979183457
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff7f03d3c3f7f0fd3fff000f1000c0f0fc3cff00ff1
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff203fcc33ff3fff7fffdfcff40ffd0fff403f2
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 14982247477
noncomputable def c2423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc30f3c3c00c3030c0f00fc
noncomputable def c2423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c32f0c83f2c3c4cf13ff3ffc03c7cf1
noncomputable def c2423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2423tll c2423tlr
noncomputable def c2423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3ce3f3bfce333bcceffc8c0ef0383ce
noncomputable def c2423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2423trl c2423trr
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2423t⟩
theorem c2423tll_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tll.values = true := by
  decide +kernel
theorem c2423tlr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tlr.values = true := by
  decide +kernel
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2423tll c2423tlr (by decide +kernel) c2423tll_closed c2423tlr_closed
theorem c2423trl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trl.values = true := by
  decide +kernel
theorem c2423trr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trr.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2423trl c2423trr (by decide +kernel) c2423trl_closed c2423trr_closed
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 14985447477
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc0ff300fcbf00e0cffc00f13c3cbf0fc000c0f0fcf00c7f0f2
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 14991847477
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff03300fcbf00e000c0f0fc003c7c033
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 14998247477
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbffc03c7c323cf3f3c00c0c3cf0f3cfc
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffffceffcbc0ef3383f3
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 15020647477
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fcfff0fcfcfefff8cff0fc80f1f0cbcfc00c3c3cfff3c3e
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 15023847477
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fcc03f2000c0f0fc003c7f03e
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 15030247477
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccfff3ffffef0fbcfe0fcfc32fff00f1f3f0030f0f0cfc3ff03f2
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 15036647477
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc320fcbffc00c3c3cf3f00f1
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccfff3ffffef3f83fe3ff83f3
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 15039847477
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff0fcfcfefff8cff0fc80f1f0cbcfc00c3c3cfff3c3e
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 14979095497
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cfcfff00f10cf0f3c00c3c30f0f3f3c
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0fccff3f0cccf3f3cfff3
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 14979103497
noncomputable def c2433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c2433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c2433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2433tll c2433tlr
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33ffcf3f0cff3303cbccd3f37fcd0fc83f3
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2433t⟩
theorem c2433tll_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tll.values = true := by
  decide +kernel
theorem c2433tlr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tlr.values = true := by
  decide +kernel
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2433tll c2433tlr (by decide +kernel) c2433tll_closed c2433tlr_closed
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 14979175497
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c7cfc00c3c30f0f03fc
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fcbc330fcccff
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 14979183497
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f133f7cfdf3f3ffc00c3c30f0f00f1
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f3fff43f2f0cfc3f
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 14979047537
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc80f10fc43f33ff3cfc0ff3c3c00c03f033f3ffc
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 14979095557
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f23334fcd0fcfcfcfff033c00c3c3cfcf00f1
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 14979103557
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8ccd3f343f203c7ffc00c7f3c00c3c3cf3f030d
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 14979175557
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f233f4ffd0fcfffc03c7cfc00c3c3c0ff03f1
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 14979183557
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f20ff4ffd0fcc0f10fc7cfc00c3c3cfff0cfd
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 14982247577
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00c303cf0f0cfc
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33383ce33c83f23fc8fce
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 14998247577
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3f383f233383f303c7cfcfff033c00c3c3cfcf00f2
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 15014247577
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfe3ff83f3fff00f100c3c3cf3f03f2
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 15020647577
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccfff3ffffef3f8ffe0fcfc3ef0c83f2fff0030f0f3cfc03c4cfe
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 15030247577
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 15036647577
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffe0fcc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 15039847577
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 14979047597
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ffffc00c3c3cf3f00f1
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 16259055237
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f23cf34f0cdfc337f3cdc03c7c0cc003c7000c000c30030f0033c0f1
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0ffff33fffcfff3ffffffcfcff33ffcc0ff33cfcbf3f2c3fcc33ff
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 16259055297
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc03f2c0fcbc3f2c03c4f0cd000c3c00c003c7f0cd
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffffff30cfff33ffc3fcfcff33c0cff03303fccfff3
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 16259055337
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cffcf0cd0033430cd00fc8c00cf0030f030000c030300003000f1
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 16259055397
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c0cff03303fccf0cd000c3c00c003c403f2
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 16259055437
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f0cdc03c400cdc0337003cf00f33030000c03030000f000f1
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fffcffcfff3fffcc33ff03fcf0ff300fcb03f2f0fcbcff3
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 16259055497
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf033fc0cc0ff33c33403f2000c3c03c003c73033
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 16259055537
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff00ffc00ff0c0fcf03f0c3fc3ffc00ff00ffc033f0000c0f0f03cfc3c03c
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff03fc8ffcd00fc80ff303f3433cd3cf340ff1f3ff000f13c3343fcd
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 2) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 2) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 2) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 16259055577
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc03f203fccf0cd000c3c03c003c4f0f2
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 16259063217
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400dc0340f100c0031c0c70f1
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff343cdc334ccdf3373cd
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2457tll c2457tlr
noncomputable def c2457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffffcccff0fff3f3ffc83f3cfc8cf2f3c83f23fc8ff3
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  decide +kernel
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 16278271217
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cffcc00e00fc8000ef003800cd0c334f030000c03030003c4f0cd
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 16294271217
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f0334f0cdfc33700f1003373030000c03030003c700cd
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fffcffcfff3fffcc33ff03fcf0ff3000fb003ef00fbcff3
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 16310271217
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f343fcd0cf340ff13c334f3cd3ffc00ff00ffc033f0000c0f0f03cfc000f1
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3ffff3ff80ffe33ff80ff330ffbc0fe00ffbc03e00fc80ff2303fbc3fe
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 16278279217
noncomputable def c2461tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x98800361502633c3d8562c580002810000000ca040004f0f281000139e1f4000496787d80000000060009880b87b0026339e1ec0004ce787d8
noncomputable def c2461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22c5ce739e1051739ce7862c596739e1051659ce78536596739e18b1602ce78414580b39e100125c3ed14004cf0fb454d96001678536580b39e1
noncomputable def c2461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82901541) c2461tll c2461tlr
noncomputable def c2461trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9b4e73c2e0000329d20c09b1673c2e4c5939cf0b800a4e73c2e026c02cf0b93161673c2e00000194e0800061e53824c5800170b800a1673c2e
noncomputable def c2461trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26d39e16fc09b16785bf4c5939e16fc00a4e785bf026c02e16fd31616785bf4c58000163c004806589f0013879627c00a16785bf
noncomputable def c2461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63599747) c2461trl c2461trr
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1332998519265) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf059e005c4e732ce602ce787e1e500ca00140018000), (unpackWindows 6 3 5 0x9b0014026298b00048000), c2461t⟩
theorem c2461tll_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tll.values = true := by
  decide +kernel
theorem c2461tlr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tlr.values = true := by
  decide +kernel
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82901541) c2461tll c2461tlr (by decide +kernel) c2461tll_closed c2461tlr_closed
theorem c2461trl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trl.values = true := by
  decide +kernel
theorem c2461trr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trr.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63599747) c2461trl c2461trr (by decide +kernel) c2461trl_closed c2461trr_closed
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1332998519265) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 16310279217
noncomputable def c2462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c33400f1c03c430cd3cfc3f3f0000c033f0ccfc33031
noncomputable def c2462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8ffcdfff3403f2f3f343fcd03f370fcd33f373fcd
noncomputable def c2462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2462tll c2462tlr
noncomputable def c2462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3f0fc8c0fef03f8cff3
noncomputable def c2462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc33ffccffcf3ffc0ffcc3ff300ffc03f00fffc3ff
noncomputable def c2462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c2462trl c2462trr
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2462t⟩
theorem c2462tll_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tll.values = true := by
  decide +kernel
theorem c2462tlr_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tlr.values = true := by
  decide +kernel
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2462tll c2462tlr (by decide +kernel) c2462tll_closed c2462tlr_closed
theorem c2462trl_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462trl.values = true := by
  decide +kernel
theorem c2462trr_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462trr.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c2462trl c2462trr (by decide +kernel) c2462trl_closed c2462trr_closed
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 16259095257
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370f10fc73f13c3303100c0c0c0c300f1
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33c83f2f334fcdff34ff2
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 16259095337
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f337fcd0fcc0f1f034c0c00c000c3c33f0d
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 16259095357
noncomputable def c2465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f337fcd0fcc00df034f0c00c0c0c03c7f0d
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2465t⟩
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  decide +kernel
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 16259095437
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffffcd0fc83f3f3343cdf037f0d3334fcd
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 16259095477
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83f3ff37c0df334f3c00c0c3c03c7c32
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 16259095537
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffff37f0df3343f20fc40fc03c4c3c00c03f03cf3c0d
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 16259095557
noncomputable def c2469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbccdff343f3fc340f1f034c3c00c03303cf00cd
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2469t⟩
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  decide +kernel
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 16259103217
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03cbccdff343f23c34c0df0340f100c00310037f0d
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 16259135257
noncomputable def c2471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c2471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d03c70f1c0f40fd
noncomputable def c2471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2471tll c2471tlr
noncomputable def c2471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfc8ff2ffcbcf23ff7ffd33c83f2
noncomputable def c2471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c2471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2471trl c2471trr
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tll_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tll.values = true := by
  decide +kernel
theorem c2471tlr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tlr.values = true := by
  decide +kernel
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2471tll c2471tlr (by decide +kernel) c2471tll_closed c2471tlr_closed
theorem c2471trl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trl.values = true := by
  decide +kernel
theorem c2471trr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trr.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2471trl c2471trr (by decide +kernel) c2471trl_closed c2471trr_closed
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 16259135297
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff0333c3f403f2000c3f00c003c7c033
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 16259135337
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffd0fc83f333f7cfd03c7c3dfcf4ffd
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 16259135357
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7fcc03c4c3dffc3c0c00c3c30f3c3ccc
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fcffdfcf4cfdf3f7ffd
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 16259135437
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbcfdfff43f3f0f7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 16259135477
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ff0cffc0ff3fc0c803f23c3fff03d3c3f7f03c000c3f030003c7f0fd
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 16259135497
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fccf0fd000c3f03c003c403f2
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 16259135537
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ffcfd0fc7c3d33f7ffd
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 16259135557
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff7cfd3ff43f2f0f7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 16259135597
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc3f3fff43f233fccfd03c7c3df3f0030f0c3c3cfff3cfd
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 16294351217
noncomputable def c2481t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00fcbf03e03fccf0fd000c3f030003c7f0fd
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2481t⟩
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  decide +kernel
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 16259175237
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7c3d33f40f13f33fccc3c43cc3333ccc0330030003300cc3333cc
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffff333fc3ffcfcfff20fcf3f2fff43f23fc8ff3
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 16259175257
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ff3fdc3f7cfd0ff7ffd
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 16259175337
noncomputable def c2484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f3f7ffd0fcc0f1f0f4ccc00c030c3f33f3d
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  decide +kernel
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 16259175357
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff7f3df3f43f2f0f40f10fc4ccc00c00f03f3033d
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 16259175437
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333ffffdf0f4cfdf3f43f2
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 16259175457
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffd0fc83f303c7c3d00c0cfc3ff3cfd
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 16259175537
noncomputable def c2488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbcfdfff43f30fc4ffc03c4cfc00c03f00ff3c3d
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2488t⟩
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  decide +kernel
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 16259175557
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc83fdfff43f3f0f40f10fc4cfc00c03f03ff3cfd
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 16259175597
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 16259183217
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f23ff7ffd0fcccfdf3f43f100c00f1f0f43fd
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 16259199217
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ffcfd00c00f1f0f7ffd
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 17542247457
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc800cec03c403f2c0fc83031cc0c7003c000c0003cf00f000f1
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fffcffcfff3fffcc33ff03fcf0ff3f0338f0cefc33bcff3
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 17558247237
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c0c3c300f1ccc30f000c30300cc33f0
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff383f333ffcce0fcbc0efc383ce
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 17558247337
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffffcefc3bcce0fcc0f10fc8c0c00c000c3c33c0e
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 17558247377
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffffcefc3bcce0fcc3f20038f0c00c0c0c03c7c0e
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 17558247457
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf10cf0f3c00c033030f3c31
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfceff383f3333bcce0fcbc0efc383ce
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 17558247537
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff33bc0efc3bfce0fc40fc03c4c3c00c03f03cf03f2
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 17558247577
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffff380cef3383f3f0380f10fc8c3c00c03303cf3f0e
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 17574247237
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7f0cc003c7c0f1f0033f00c000c30030f00c0f0cc
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc0ff30cffc3fff0cff8f3fe3cfcbf3f23c3fbf3fe
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 17574247257
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc0ff33c3fbf0fe0cffcf0f2fc3cbc031000c3f00c003c403f2
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 17574247297
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff03300fc8f0fe000c3f00c003c7c033
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 17574247337
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc03f23c3f80ff33c033f00c000c0000c0c03000f1
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 17574247457
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3fbf0fe03fcc00f1000c3f03cfc0c403f2
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 17574247497
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fcc03f2000c3f03c003c4f0fe
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 17574247537
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcfffe03fcc33ff03fc8f0fe003c40ff100fc8f3fe
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 17574247577
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33ff3c3f80ff3003c40030fc0f003f2
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 17590247237
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc80f13f33fccc3c43cc3333ccc0330030003300cc3333cc
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffff333fc3ffcfcfffe0fcfcfef0f8cfe3ff8ff3
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 17590247337
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0fcc0f10fc8ccc00c030c3f33c3e
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 17590247377
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff3f833efcfbffe0fc80f10fc4ccc00c00f03f33c3e
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 17590247537
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f83f30fc4ffc03c4cfc00c03f00ff03f2
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 17590247577
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f30fc80f10fc4cfc00c03f03ff3c3e
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 21379079257
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00fc3f20fcc0ff03340f10fc43f000c00f00f303cd
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 21379135257
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1cff30c03103f3033ccccf303fcc0c3333ff0cc0300ff0000c330300ffc330cc
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff30ffc33ff03fcc03f203fc803ff0c3c80ffd33ff403fd300f4c0fd30ff730f2
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 21391847277
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00fc3ce0fcc0ff0fc80f10fc43f000c00f00f300ce
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 21420647277
noncomputable def c2516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff300fccc3f30cfcc30f3033cc000c003ccc0f3333cc
noncomputable def c2516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ec0fc8c3f20c0fbf032003c700f13c0c803f2
noncomputable def c2516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c2516tll c2516tlr
noncomputable def c2516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ffb03fe30ff830fe003fb00fe303fb30fe
noncomputable def c2516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ff3c3fc33ffccffc30ff33fcc3ff3cffcf30ff
noncomputable def c2516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2516trl c2516trr
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2516t⟩
theorem c2516tll_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tll.values = true := by
  decide +kernel
theorem c2516tlr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tlr.values = true := by
  decide +kernel
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c2516tll c2516tlr (by decide +kernel) c2516tll_closed c2516tlr_closed
theorem c2516trl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516trl.values = true := by
  decide +kernel
theorem c2516trr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516trr.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2516trl c2516trr (by decide +kernel) c2516trl_closed c2516trr_closed
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 21379047397
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303c43f10fc83cc00c00f03330fcc
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc33f0fccff3f0fff3f
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 21379063437
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4f3fcfcff00ffc3c3f3f0fc000c3f030fc0f033fc
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff3f303fcff0fff03c803f2f0034f0cdfc334f3f3
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 21379079437
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfff33fc0ffc3fc3ff0fcffcd0fc83cd3337ccd3f3703f
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 21379095437
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f23f37fcd0fccccdf337ffc0ff0ffc03c43cd
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 21379103437
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc40f13ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbfcd03c83f3f337f0d333430d3037c0d3c34fcd
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 21379119437
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfc3f30cfff3fff37ccd3f343f1fff00f133343f2
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 21379175437
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 21379183437
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fcffd33f7cfd0ff7ffd
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 21379199437
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffc3f20fc4cfdf3f43f3
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2526M : Machine 4 := unpackMachine4 21379063457
noncomputable def c2526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff03ffccfff0cffc03ff30ffcf3ff0f3fc0cff333fc30ff0003000ff303fcf0ff3f3fc
noncomputable def c2526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf34f0cd0c33730cdfc334c0cd30037c00dc03c40031c00c400f1c0037c0cd
noncomputable def c2526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2526tll c2526tlr
noncomputable def c2526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcf33f33cfcfc3f3c0fccc3f30cfcfc3f2c0fc8c3f2f03c800f2c03c8c0f200fc803f3
noncomputable def c2526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffccffcf3fffc3ff30ff3c3fc33fffffcf3ff33ffcfcff3c3fcccff30ffcc30ff
noncomputable def c2526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2526trl c2526trr
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2526t⟩
theorem c2526tll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tll.values = true := by
  decide +kernel
theorem c2526tlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlr.values = true := by
  decide +kernel
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2526tll c2526tlr (by decide +kernel) c2526tll_closed c2526tlr_closed
theorem c2526trl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trl.values = true := by
  decide +kernel
theorem c2526trr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trr.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2526trl c2526trr (by decide +kernel) c2526trl_closed c2526trr_closed
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 21379079457
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0fc83f3c0ff0ff
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 21382247477
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc0fff00ffcc3ff0cffcc03f0c0fc000c0c030003f3c0fc
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f2c03c430f13fff3fffc003c730f1
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf33ce3cf3bf3ce30f3bc3cecc03803cec0f3833ce
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc33ffccffcf3ffcffccfff333fcfcff30ffcffff3
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 21420647477
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccfff3ffffef3f8ffe0fcfc3ef0c83f2fff00300ff0ffc03c4cfe
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 22659055297
noncomputable def c2530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fcc03f33fc3f10f343cc00c00cc03c43f2
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2530t⟩
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  decide +kernel
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 22659119217
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3f20ccc3cd00c00f13334fcd
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfc3f0cfccff
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 22659135237
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c0cc000c3000c3033033cc
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff43ffdcfff4cffdc03c40ffdc3ff7cffd
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2532tll c2532tlr
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfff33ff3cffffff3cffccfff30cfffcff3c3fcccff3f0fc803f2c0fc8c3f203fcc3ff3
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 23974247277
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe0c3f8c032f00c803f2fc03033cc000c3300c3c03000f1
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f0cffff0f303fccf03f0c3cf30f33c3fbf0fe03ff8f0f3
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
