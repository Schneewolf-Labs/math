import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1596M : Machine 4 := unpackMachine4 23052261397
noncomputable def c1596tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f00c3c330f000fc0c0f0000c000f0c03c3c0f0
noncomputable def c1596tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc700f100fc7f031f0fc0f0ccfc33000f1
noncomputable def c1596tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c1596tlll c1596tllr
noncomputable def c1596tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc4f3f1f0fc433f1ccfc7f3f1
noncomputable def c1596tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff730fd00ff4f03dcffc4fff1fffc430fd
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1596tlrl c1596tlrr
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1596tll c1596tlr
noncomputable def c1596trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e003cb00f2c0038c032f0ff40032c00cbf032
noncomputable def c1596trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338c0cef0338c30e0c038030ec0c3bc30e
noncomputable def c1596trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1596trll c1596trlr
noncomputable def c1596trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccef33383ccecf33b0cce3c33bf0ce03338ccce
noncomputable def c1596trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccff333f3ccfff3ce0cf3b33ce3cf38333f
noncomputable def c1596trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c1596trrl c1596trrr
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1596t⟩
theorem c1596tlll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlll.values = true := by
  decide +kernel
theorem c1596tllr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tllr.values = true := by
  decide +kernel
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c1596tlll c1596tllr (by decide +kernel) c1596tlll_closed c1596tllr_closed
theorem c1596tlrl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlrl.values = true := by
  decide +kernel
theorem c1596tlrr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlrr.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1596tlrl c1596tlrr (by decide +kernel) c1596tlrl_closed c1596tlrr_closed
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trll.values = true := by
  decide +kernel
theorem c1596trlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trlr.values = true := by
  decide +kernel
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1596trll c1596trlr (by decide +kernel) c1596trll_closed c1596trlr_closed
theorem c1596trrl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trrl.values = true := by
  decide +kernel
theorem c1596trrr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trrr.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c1596trrl c1596trrr (by decide +kernel) c1596trrl_closed c1596trrr_closed
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 1292261497
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf1f3c0cfc00c303033c3cfc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc32303bc0e3ff7ffd33f7cfd0ff7032
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 14092261497
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7cf000c3c3033c0cfc
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc32303bffdf3f43fd3ff7032
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 2572261597
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cfcf0c7cf000c0cf033f00f1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf30383cfcf3fffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 3852261597
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4cfcf3f0cf000c00f0c3c3cf0
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4ff1c3c43f1cfc7ff1
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bc320038032cff4ffdfff7032
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcce033b0ce33383cf
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 7692261597
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4c96400001405f7ca0001dd6885f28000775a0d84e0001dd680004c7456549000050001dd280000000000c000000595583004c9640007445000055958dd28
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x132591d158d5585f7c01dd7ca4d85f00775f2964d8401dd7ce404c90000191d00001558314040000007753150000158dd4c55f7df00775f29
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x559558a0e7ca6800001c0a139a0000070200014000028389645000007020004c000725d400135958c9750132515956634014a00000702
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4c90074566785f7c000729d8d85f0001ca76000011595593c014a4565635a85f2800006878d84e00001a1e64d8400073919f7df0001ca76
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 553921932171806) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165257464275289) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x165635955874564565401d10001c0000), (unpackWindows 13 3 6 0x193613617e17df7df7d32590004cd84e2593617ca7df2804c9000140000), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 553921932171806) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165257464275289) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 8972261597
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3d0fcf7f3f10cfc4f3f13c0f7f0fcfc0c430f0000c3c0f03c3f000f1
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff0ce0c038f0ce0cf3cc032fc0c803fdffcf430fdc00cbc00e
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 10252261597
noncomputable def c1603tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc0cff003fc30ff0f3fc3c0f00c3c300f0000c000f0303c330f0
noncomputable def c1603tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f13cfc7c3f1c0fc4c3f10cfc400f1c03c7f0fcfffc0f0fcfc0c403f1
noncomputable def c1603tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1603tlll c1603tllr
noncomputable def c1603tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd3c3f7f03dfffc4f03d0c3f43ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c1603tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cffd0fff70ffdfcff40ffd33ff433fdccff4c3fd00ff703fdf0ff4f3fd
noncomputable def c1603tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1603tlrl c1603tlrr
noncomputable def c1603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1603tll c1603tlr
noncomputable def c1603trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff233fcbc3f2c0fc8c3f203fc8c032fc0c800323fff7fffdc00c803f2
noncomputable def c1603trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0effc383f0e33c3bcf0ecfc38300e03c38c00e0003b000ef003b0f0e
noncomputable def c1603trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c1603trll c1603trlr
noncomputable def c1603trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf38c3ce00f3b03cef0f3b30ce3c33bc0cec0338c0ce0c33bf0ce
noncomputable def c1603trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cf3ff3bffceccf3fcfce0ff3b0fcefcf380fce33f3b3fce
noncomputable def c1603trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1603trrl c1603trrr
noncomputable def c1603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1603trl c1603trr
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1603t⟩
theorem c1603tlll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlll.values = true := by
  decide +kernel
theorem c1603tllr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tllr.values = true := by
  decide +kernel
theorem c1603tll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1603tlll c1603tllr (by decide +kernel) c1603tlll_closed c1603tllr_closed
theorem c1603tlrl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlrl.values = true := by
  decide +kernel
theorem c1603tlrr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlrr.values = true := by
  decide +kernel
theorem c1603tlr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1603tlrl c1603tlrr (by decide +kernel) c1603tlrl_closed c1603tlrr_closed
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1603tll c1603tlr (by decide +kernel) c1603tll_closed c1603tlr_closed
theorem c1603trll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trll.values = true := by
  decide +kernel
theorem c1603trlr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trlr.values = true := by
  decide +kernel
theorem c1603trl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c1603trll c1603trlr (by decide +kernel) c1603trll_closed c1603trlr_closed
theorem c1603trrl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trrl.values = true := by
  decide +kernel
theorem c1603trrr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trrr.values = true := by
  decide +kernel
theorem c1603trr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1603trrl c1603trrr (by decide +kernel) c1603trrl_closed c1603trrr_closed
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1603trl c1603trr (by decide +kernel) c1603trl_closed c1603trr_closed
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 14092261597
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30383ff3fff0320ff4ffdfff7c32
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 15372261597
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30383ff3fff0320ff4ffdfff7c32
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 16652261597
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ff1f0f73f1c3c43f13fc7c3133f3cfc33c003003c30f0f3c00f1
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff338c0e33383fff0c8032c0c8ffd0ff73fdfff700e
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 20492261597
noncomputable def c1607tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a6e0000a07dd50007de05798001f7819e60007de0002277d66900028007da80000000060000056751808a6e001de53bd50007de0
noncomputable def c1607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ccf00fbeb157ba03efaa59ee80fbea92abc03efac7bde80fbea900013a8ca0400000fb89504520002e77dde80fbea9
noncomputable def c1607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1607tll c1607tlr
noncomputable def c1607trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19e60000c1e000b59d543bbd50000c1ef754000307bccc00003824dca0000e080550000382eab00000e08002800050e
noncomputable def c1607trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11480efadf57ba001d5b99ee800756e0000faceb1fbde800756e2abc77d59395e600eff560154facfd5bdde800756e
noncomputable def c1607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4178734773822) c1607trl c1607trr
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281731309) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a9df57d6603bc0038000), (unpackWindows 16 3 5 0xf33c55799eeabddf77bdef629b80116798af33dd577aa015408a40028000), c1607t⟩
theorem c1607tll_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tll.values = true := by
  decide +kernel
theorem c1607tlr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tlr.values = true := by
  decide +kernel
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1607tll c1607tlr (by decide +kernel) c1607tll_closed c1607tlr_closed
theorem c1607trl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607trl.values = true := by
  decide +kernel
theorem c1607trr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607trr.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4178734773822) c1607trl c1607trr (by decide +kernel) c1607trl_closed c1607trr_closed
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281731309) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 21772261597
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c4cf000c00f0c3c3cf0
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff7ff10fc73f13fc7c3d
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec038c0e033bc32fff4032c0c800e
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcfcef3383cecf3bfce
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 23052261597
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f1003c7f0fcfc0c700f1cc3c3c0f00c3c300f0000c000f0303c0f0fc
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fd000cb03fdcc3f403fd30ff7f3f13c0f733f1f0fc433f13cfc430fd
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1609tll c1609tlr
noncomputable def c1609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3b03ce3c33830cecc33bf0ce0033bc00e0c038000e300cbf0323003b00ce
noncomputable def c1609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc33ff3ff3bffceccfffcfce0ff3b0fcef0f380fce33f3b3fce
noncomputable def c1609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1609trl c1609trr
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609trl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trl.values = true := by
  decide +kernel
theorem c1609trr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trr.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1609trl c1609trr (by decide +kernel) c1609trl_closed c1609trr_closed
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 2636277217
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf1f3c7cf000c303033c00f1
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff038c03333f032cff4ffdfff4c0e
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 2764277217
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03333f3fdc0c8c0ec3c703d00c0cf003c43fd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 2828277217
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03333c003c0c8c0ec00f03d0ff40f100c0cf0c3c73fd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 3020277217
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccfcff7032303803dc0f40f100c0cf0c3c43fd
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 3084277217
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d0ff4ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf333bcce300c00ec0380323ff7ffdc0c8c0e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 3468277217
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cc0efff703230cf3fdc0f43fd03c403033c3cf0c3c4ffd
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 3724277217
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdffc73f13fc703dc3c7cf003c70f000c00f033c03f1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fccec338cce30cf00e303b032fff403200380ce
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 3788277217
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33cccf30cf03230380cf0ff403dc0f40f100c0cf0c3c73fd
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 5196277217
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f0323038003c3c43fd00c0cf003c73fd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 5644277217
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43fd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff338003c03f00e30380323ff7ffdc0c8cce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 5836277217
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c033c0c8c0ec0cc3fd03f70fd03c403030c0cf0c3c73fd
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 6284277217
noncomputable def c1621tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1621tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbffd00cb0320ff73fdcfc4ff1ffc4ffd
noncomputable def c1621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1621tll c1621tlr
noncomputable def c1621trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff3bcce0f3b3ce033b0ce003b00e3038cce
noncomputable def c1621trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf003f00f033fccf
noncomputable def c1621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1621trl c1621trr
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621tll_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tll.values = true := by
  decide +kernel
theorem c1621tlr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tlr.values = true := by
  decide +kernel
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1621tll c1621tlr (by decide +kernel) c1621tll_closed c1621tlr_closed
theorem c1621trl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621trl.values = true := by
  decide +kernel
theorem c1621trr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621trr.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1621trl c1621trr (by decide +kernel) c1621trl_closed c1621trr_closed
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 7692277257
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03230380f100c0cf00c303fd
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 7692277357
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdc0c80310cc40f10c300cc00c0cf03fc03cc
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0e3c38ccf33cb3f2ccc8f32c3c8ff2
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 7692277457
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3c03c433c00c0cf0f3c0f3c
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0e333f0320ff4ffdfff4c0e
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 9804277217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4f3dfcf40f100c0cf0f3c033d
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc0efff70323038cf3
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 11916277217
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3c3b3f23038003ccc83fdc0c8ff000c0cf003c70f2
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 12044277217
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x838ca06f751d9bac80000000ca04b751d9bac855d403eeb22f7500fbac855d4766eb200553219ac8bdd4001eb22ea90007ac82dd4001eb2000000001800001041c6000028007aa855d4001eb20b7500fbac8
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbdeecdd6ea4b7bb375ba955eecdd6ea405bb375ba955ee7dd6ea6f7b9f75ba9baaecdd6ea6eab9f75ba9000b0cd6ea405b9f75ba955ee03d6ea405b80f5ba9baae03d6ea4b7b80f5ba9bdee03d6ea4b7b9f75ba9
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaae001d55aea90007db2baa403b3708055320891ebdd4000247aea9000091e2aa47643288002c10750e0000c820e08002800050ebaa40000e0957500f5bc9bdd403d6f24055000038254a40000e09575000091e
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x780076570000764100c00000ec83fbdd4001e5baf7b9d9b5562dd4764259af7500ec96e2dee766d55957b80fb556bdee03ed55805bb21955655ee001d55af7b80075562dee03ed55957b9d9b556
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066052950) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787322198985) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1d9b01f6c864ec800ec6411041c0038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066052950) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787322198985) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 12556277217
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001048ca06f7500fbac82dd403eeb2157500fbac80154766eb815750007ac8bdd4001eb200028007aa80000000060000032091802dd4001eb22ea90007ac8
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacdd6ea4b7500f5bc92dee7dd6ea557b9f75ba9bdee7dd6ea6f7b80f5ba9016e7dd6ea4b7b80f5ba9016e03d6ea6eab80f5ba955ee03d6ea6eab9f75ba9
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa4001f6c8aac00ecdc2bdd4000247aea9000091e01547643098002800050e000ac82543aea90000382bdd403d6f24055000038254a40000e09575000091e
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b20fc0078007657bdd4001e5b8b7500ec96e0000764120d57b80fb556bdee03ed55af7b80075562dee001d55957b80075562dee03ed55805b9d9b556
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207132640598) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516966345) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x766c07d9d9001d8c8240038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207132640598) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516966345) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 12684277217
noncomputable def c1629tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000938ca04aa91d9bae055d403eeb22f7500fbac8baa4766eb82f750007ac82aa4001eb200028007aa800000000600000412718055d4001eb22ea90007ac8
noncomputable def c1629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553375bc955d4cdd6f2557500f5bc9bdee7dd6ea405500f5bc9bdd403d6f24aab9f75ba9baae7dd6ea557b80f5ba92aae03d6ea6eab80f5ba9bdee03d6ea557b9f75ba9
noncomputable def c1629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1629tll c1629tlr
noncomputable def c1629trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea90007db254b003b3708055320991ebdd4000247aea9000091e2aa47643098002800050e000b049d439529000038201540000e0aea900003820000c824e09575000091e
noncomputable def c1629trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b20fc0078007657bdd4001e5b957500ec96e0000764120ef7b80fb5562aae766d55af7b8007556baae001d55957b800755655ee03ed55aeab9d9b556
noncomputable def c1629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733231478102) c1629trl c1629trr
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261276314569) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3b3603ecec800ec6413049c0038000), (unpackWindows 11 3 5 0x17bdd57bdd572aaf7548aa95eea55d402a80028000), c1629t⟩
theorem c1629tll_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tll.values = true := by
  decide +kernel
theorem c1629tlr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tlr.values = true := by
  decide +kernel
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1629tll c1629tlr (by decide +kernel) c1629tll_closed c1629tlr_closed
theorem c1629trl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629trl.values = true := by
  decide +kernel
theorem c1629trr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629trr.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733231478102) c1629trl c1629trr (by decide +kernel) c1629trl_closed c1629trr_closed
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261276314569) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 15436277217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c7cf000c303033c00f1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcc0e3ff7ffdc0cbc0e
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 15564277217
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc0efff7032f00fc3d0ff7cf000c0cf003c4ffd
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 15628277217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7c3d0ff40f100c0cf0f3c30f1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc003fff7032303b003
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 15820277217
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff303bffdc0cbc030ff4c3df0f7cf000c0cf003c4ffd
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 15884277217
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff03b032303bc033ff7c3d0ff7cf000c0cf003c7ffd
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 16268277217
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc0efff7032f0cfc3d0ff7cf000c0cf003c4ffd
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 16524277217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff333bccef0cf032c03bffdcff4ffd00c8c0e
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 16588277217
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc0efff7032f0cfc3d0ff7cf000c0cf003c4ffd
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 16652277217
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc0c8c0ef0383fd3ff7cf000c0cf003c7ffd
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 17996277217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cf1f3c7cf000c303033c00f1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc0efff7032303bc03
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 18636277217
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc0efff7032f0cc3fd33f7cfdf3c0030f0c0cf003c4ffd
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 20492277357
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33c8ff230380f10ff43cc00c0cf00cc7032
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 24460277217
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc3fdc0c80f100c0cf003f4c0e
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 24716277217
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf0ecfc8c0e0f0f3320ff70323fc00300cc0cf003c70f2
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 24844277217
noncomputable def c1644tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x838ca065ad0007ac80154d8e6b2000000032812dd4001eb22f750007ac8000000006000004507180000a001eaa35750007ac8
noncomputable def c1644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea90000382000b1cd6ea552d00f5be901540000e0b57b80f5ba9016e03d6ea4b7b80f5ba9bdee03d6ea65ab80f5ba9
noncomputable def c1644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1644tll c1644tlr
noncomputable def c1644trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x152d0007d3696b40002478055362891e2aa476c728af75000091e0000d8a0e08002800050e000b141d43b575000091e
noncomputable def c1644trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780076d72dd476c65980001db1403000003b62fe5ab80075562dee001d55af7b8007556d5ee001d55805bb639556
noncomputable def c1644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206462496070) c1644trl c1644trr
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687497859970) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd8e4ed880ed6c51141c0038000), (unpackWindows 14 3 5 0x25ad2a5a96afabdef7b96f7016f754b5755eea2dd402a80028000), c1644t⟩
theorem c1644tll_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tll.values = true := by
  decide +kernel
theorem c1644tlr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tlr.values = true := by
  decide +kernel
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1644tll c1644tlr (by decide +kernel) c1644tll_closed c1644tlr_closed
theorem c1644trl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trl.values = true := by
  decide +kernel
theorem c1644trr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trr.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206462496070) c1644trl c1644trr (by decide +kernel) c1644trl_closed c1644trr_closed
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687497859970) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 25100277217
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcffc0c83fd3ff40f100c0cf033f4c0e
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 25356277217
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea90000382563403d6fa40550000382d5ee03d6ea400000f5795bdee03d6ea71ab80f5ba90000000ca075750007ac8c6b4001eb200028007aa8000000006000003629180bdd4001eb200004523281
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b62fc00780076d7c6ae001d55af7b8007556d5ee001d5580001db14835634001f4db1ad000091e015476c709af75000091e000a0001438002b62950ed5d40002478aac00edd46
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687497859970) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db101dad8a40038000), (unpackWindows 11 3 5 0x18d6958d1558c6afabdef7beaeabdd402a80028000), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687497859970) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 25484277217
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd6a40000e080550000382baa40000e0b1ab80f5ba9bdee03d6ea757b80f5ba9963403d6fa400024e3281c6b4001eb200000003281bdd4001eb2000000001800001149c6000028007aa8d5d4001eb2000000f5795
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x780076d7000076c520c00000ed8bfd5ee001d55952c00edd46bdee001d55b1ab80075562aa476c709b1ad000091e0154d8a647af75000091e000a0001438002c52750ed5d4000247a58d0007d36
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56791938) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xed880ed6c53149c0038000), (unpackWindows 12 3 5 0xc6b52c6952c6357d5ef7bdcaa96aeabdd402a80028000), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56791938) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 12293217
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x193980f19a19ce603c6684a8600f19a10001158ca0400000f1595432603c668593400078b89cd0001e2e000280078a0000000006000001e2b1804310001e2e00000003281
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64e6001d11a7398007446015003c58b8a8600074464326001d1190c4000071e64d00001c78002800040e621c0000e0a6870000382000a78ad03a734000071e
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278ac0038000), (unpackWindows 10 3 5 0x2739b273432654327343268431002a00028000), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 12309217
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ce603c66840540000382732603c668400000f1595439803c668593980f19a10000000ca0593400078b89cd0001e2e000280078a00000000060000045671807310001e2e00002ce3281
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x193980074469ce6001d1190e60007446015078adc78a8700f162e7326001d119cc4000071e64d00001c78002800040e9a1c0000e080001e2b382000b159d03a734000071e
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685506229122) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c57159c0038000), (unpackWindows 11 3 5 0x139cd939b9932a1c87327343268731002a00028000), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685506229122) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 76317237
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fdc0c8c0e03303cc00c0cf000300f1
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 76317257
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330380c3c0c80fd0ff4c3203c43cc00c400c00c0cf0033003d
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 76317277
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc403fd00fc433f13cfc430f000f30c0f0000c000f0f03c000f1
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce03f0c00ce0c338f0ce3003bc00ec00c8c03200038300e
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 76317337
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33038f0ec3cb032cccb3f203c40cc0f30cf000c03303fc03fd
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 76317357
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc833103c40cc00c0cf00f303fd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 76317377
noncomputable def c1655tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551eadac82dd4001eb225750007ac8bdd4001eb2000400f583c000000006000005619180000a001eaa15250007ac8
noncomputable def c1655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5b5ba92dee03d6ea657b80f5ba9bdee03d6ea405b80f5ba900010c8ca0400000f5795baa403d6ea552b80f5ba9
noncomputable def c1655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1655tll c1655tlr
noncomputable def c1655trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7500f593695d4000247af75000091e00007ac3288002d61950e92a40000e0aea90000382000a0001439525000091e
noncomputable def c1655trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7abd00c05b9ead55601547ac259a57b8007556baa4001d55952b80075562dee001d55af7b8007556
noncomputable def c1655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732561364674) c1655trl c1655trr
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b0c80f53d607ab40038000), (unpackWindows 13 3 5 0x5ef795ee5bdd52b80b7baa57baa57516ea549402a80028000), c1655t⟩
theorem c1655tll_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tll.values = true := by
  decide +kernel
theorem c1655tlr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tlr.values = true := by
  decide +kernel
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1655tll c1655tlr (by decide +kernel) c1655tll_closed c1655tlr_closed
theorem c1655trl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655trl.values = true := by
  decide +kernel
theorem c1655trr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655trr.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732561364674) c1655trl c1655trr (by decide +kernel) c1655trl_closed c1655trr_closed
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 76317397
noncomputable def c1656tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc030f0cc3c0c0f0000c000f0c03c3c0f0
noncomputable def c1656tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7c3cc003c703cc30fc3c3f000f30c3cc
noncomputable def c1656tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c1656tlll c1656tllr
noncomputable def c1656tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4f3f1fcfc433f1c0fc4c3f1f0fc733f1
noncomputable def c1656tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff7fff100ff73ff133fc7cff10ffc4fff1
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1656tlrl c1656tlrr
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1656tll c1656tlr
noncomputable def c1656trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c00ef0038c032f0ff40032c00cb000e
noncomputable def c1656trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38f0cef033830cecc33bf0ce
noncomputable def c1656trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1656trll c1656trlr
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff0f3fc33ff0fcfc3c3f0ccfc30ff0fff03cfc0cff03f3c0c0f03c3c0ccf030fc0c0fc3
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1656t⟩
theorem c1656tlll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlll.values = true := by
  decide +kernel
theorem c1656tllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllr.values = true := by
  decide +kernel
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c1656tlll c1656tllr (by decide +kernel) c1656tlll_closed c1656tllr_closed
theorem c1656tlrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrl.values = true := by
  decide +kernel
theorem c1656tlrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrr.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1656tlrl c1656tlrr (by decide +kernel) c1656tlrl_closed c1656tlrr_closed
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trll.values = true := by
  decide +kernel
theorem c1656trlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlr.values = true := by
  decide +kernel
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1656trll c1656trlr (by decide +kernel) c1656trll_closed c1656trlr_closed
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 76317477
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1003c433f13cfc430f0000c0c0f0f03c003fc
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c338f0cefc33bc00ec00c8c03230038300e
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 76317537
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x65ee03d6ea6f7b80f5ba92a9803d6ea40005639281000003d5e554cb80f5ba9bdd4001eb214c50007ac865d4001eb200028007aa8000000006000001eb1ca0001003d62f00000003281
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29eb156600007abd00d97b80075562a98001d5594cb8007556bdee001d559975000091ebdd40002478002800050e62a40000e0aea900003825314000247805500f5646
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 10 3 5 0x2f7bb2f7532e5532f7532ea531402a80028000), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 76317557
noncomputable def c1659tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c403f1f0ff303fc30ff000f1cc3c3c0f00c3c300f0000c000f0303c003fc
noncomputable def c1659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff10ffc4cff1f3fc73ff103fc4f3f1fcfc433f130fc7c3f1ccfc70ff1
noncomputable def c1659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1659tll c1659tlr
noncomputable def c1659trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce3033bc00e0c03bc0cec003b0032300cbc3fdc0ff4c3fd000c8c00e
noncomputable def c1659trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc3fff0c3fc333f0fcfc3cff0ff3ce03f0f33cefc33833ce3cf3b0fc3
noncomputable def c1659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1659trl c1659trr
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1659t⟩
theorem c1659tll_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tll.values = true := by
  decide +kernel
theorem c1659tlr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tlr.values = true := by
  decide +kernel
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1659tll c1659tlr (by decide +kernel) c1659tll_closed c1659tlr_closed
theorem c1659trl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659trl.values = true := by
  decide +kernel
theorem c1659trr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659trr.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1659trl c1659trr (by decide +kernel) c1659trl_closed c1659trr_closed
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
