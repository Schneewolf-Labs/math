import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c668M : Machine 4 := unpackMachine4 5109455207
noncomputable def c668tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x238d035d7a15de681e340d01d78f79a238d034075e3de681e340d75e85779a0d68d68000075e600000000000000800000001d7a15c2000001d000001d798001d034075e3de68
noncomputable def c668tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x78e341d78f794350000007a15c21404000741d78f794350078d075e3de50d638d051d7a15ca781e341401d78f29e238d050075e3ca781e341475e85729e0000000000008501
noncomputable def c668tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8168273860610680) c668tlll c668tllr
noncomputable def c668tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1e341e857293510078d075e3ca4d4478e341d78f293518e38d075e3ca4d4400001c001d7a1410078d07a15de50d478e341e857794358e38d07a15de50d4000741d78f29351
noncomputable def c668tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d7a15c78000740000000d0a0001d075e85734280000000002147028e38d07a15ca4d45035a34001d7a16935a35a0000001c0800000215c214702
noncomputable def c668tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 544429910650950481) c668tlrl c668tlrr
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2562042539208578101) c668tll c668tlr
noncomputable def c668trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x78de3ca4e3428e38d075e85734aa340d68075e8573600000778f2938d0a38e340075e3cd2a68d698000000749801e340075e3cd2a1e38d001d78f34a878e341d7a15cd2a
noncomputable def c668trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d035a00075e3e1a38e38e15ca4e3428d035a00001d35e801e38e15ca4e3421e38e378f2938d0a38e38de3ca4e3420001e38572938d0878e38e15ca4e342
noncomputable def c668trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506776452653890) c668trll c668trlr
noncomputable def c668trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x78dd78f2904f0001d000000960dc78d034001d79a3f8e340d00075e68fc00001de8570901768d687000000240c01d034000000903000007000002405cd68d6800002581f
noncomputable def c668trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x40d68d00000069dc01d034075e85a5f8e340d01d7a1697c78e38de8572904f1e38e375e3ca413e38e38dd78f2904f0078e37a15ca413e38e38de8572904f
noncomputable def c668trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506773169410127) c668trrl c668trrr
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2540266035112021894) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8169371394383142) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x1d7a100075e00001d75e85701d78f7a15ca75e3ca7a15c2000002000000), (unpackWindows 16 4 6 0x8e38e31e38e30078e30001e335a35a8d035a8e38d01e38d00078d00001d040d68d8e340d1e340d00740d000007000000), c668t⟩
theorem c668tlll_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlll.values = true := by
  decide +kernel
theorem c668tllr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tllr.values = true := by
  decide +kernel
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8168273860610680) c668tlll c668tllr (by decide +kernel) c668tlll_closed c668tllr_closed
theorem c668tlrl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlrl.values = true := by
  decide +kernel
theorem c668tlrr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlrr.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 544429910650950481) c668tlrl c668tlrr (by decide +kernel) c668tlrl_closed c668tlrr_closed
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2562042539208578101) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trll_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trll.values = true := by
  decide +kernel
theorem c668trlr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trlr.values = true := by
  decide +kernel
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506776452653890) c668trll c668trlr (by decide +kernel) c668trll_closed c668trlr_closed
theorem c668trrl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trrl.values = true := by
  decide +kernel
theorem c668trrr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trrr.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506773169410127) c668trrl c668trrr (by decide +kernel) c668trrl_closed c668trrr_closed
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2540266035112021894) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 3) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8169371394383142) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 5109463207
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333103cc400310cf0333c00ccc43cc0cf30030c000000c0c0cc30003c0
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f203c34cf0d300cb03f100c370cf1c03c40cf100fc4c30d
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c669tll c669tlr
noncomputable def c669trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfecc0ccc0fe30cf8cf3e033f8cff2c00f8c3f2333c803f203fc8c03e
noncomputable def c669trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3f33cfcc33c3ccfcf33f3f0f3033f330fcc03c330f0fc3c30cf
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trl.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trr.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 5109471207
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd7662281000eece9ba82d8420bcebb3d583ba0bcebb3d587420bcebb3d58000000000228101dcb0674dd587420b0674dd58000ee00019d50000000000010000000cebb31005d97600019d508420b0674dd58
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xee0000058a000eecebb358a000000004538282ecb0033aed95d9760000038200000ecc4538274210d767a82d84210d767a82d01dd0d767a82d74210ce9ba82d84210ce9ba82d3ba10d767a82d000070033aeb9
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1049006278682669) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x84176000195ea3b9760033a6f684210cebb35ea3ba10cebb35ea74210cebb35ea74176000195ea01dd00674d5ea742100674d5ea741760675d9ae01dd400000ca6b2ed400000ca6841760675d9ae842100674d5ea
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8420b0675db4f82ecb00000b678420b0033ab3701dcb0675db4f7420b0675db4f5d97600009a1f000ee00009a2f0000700002717b2ec70000048301dcb0000048300007d76627173ba0b0033ab37
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2323774879016694) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 108386718) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x675d0033a00019cebb30674dd76620000200000), (unpackWindows 15 4 5 0x5d976841767417684210742103ba1001dd0000ee82ecb8420b7420b3ba0b01dcb0000700000), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1049006278682669) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 3) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 3) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2323774879016694) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 3) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 108386718) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 5109479207
noncomputable def c671tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033cc000f0330c000000c0c00c3003cc0
noncomputable def c671tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc43331cccc73fc003f00cfc00ff000031
noncomputable def c671tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c671tlll c671tllr
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf8c03e30cf8cff2333c8c3f2c00f8c0f2300c800f203c373f3100c34c30d33c340cf2
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c671tll c671tlr
noncomputable def c671trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff80ffec3ffb03fe033f8ccfe00ff8c3fe
noncomputable def c671trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf03f330fcf0cf3003cf00f3033cc03f3
noncomputable def c671trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c671trll c671trlr
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3c0fcf33f3f3ccf3033f30cfccf3c3f0f0cc3f330f0c03ccff30ffcf3ff3cc03f3f0f
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c671t⟩
theorem c671tlll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlll.values = true := by
  decide +kernel
theorem c671tllr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tllr.values = true := by
  decide +kernel
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c671tlll c671tllr (by decide +kernel) c671tlll_closed c671tllr_closed
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trll.values = true := by
  decide +kernel
theorem c671trlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trlr.values = true := by
  decide +kernel
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c671trll c671trlr (by decide +kernel) c671trll_closed c671trlr_closed
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 5109495207
noncomputable def c672tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33300c0c00c30330c0030003c00000003000cc0033c00
noncomputable def c672tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3133f003fc0cff0033c0cf30003c030f0333c0
noncomputable def c672tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c672tlll c672tllr
noncomputable def c672tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c34030d30c340f0dcfcc4000dcccc40f310fcc4c00d
noncomputable def c672tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff2033c8ccf230fc800f2330c8c33233cc8c0f2
noncomputable def c672tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c672tlrl c672tlrr
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c672tll c672tlr
noncomputable def c672trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f8cf3ec03f8c0fec0cf8c33e300fb0c3e330fb0f3e
noncomputable def c672trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33cc0cf3c33ccccf0ffe333fb03fe30ff8cffe
noncomputable def c672trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c672trll c672trlr
noncomputable def c672trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f03f3c0f0cc3c300fcf3cf33f3cffcf300f
noncomputable def c672trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf30f3f33cf33f3ccccfcfc3cc0cfcc33f3ccf
noncomputable def c672trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c672trrl c672trrr
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c672t⟩
theorem c672tlll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlll.values = true := by
  decide +kernel
theorem c672tllr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tllr.values = true := by
  decide +kernel
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c672tlll c672tllr (by decide +kernel) c672tlll_closed c672tllr_closed
theorem c672tlrl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlrl.values = true := by
  decide +kernel
theorem c672tlrr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlrr.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c672tlrl c672tlrr (by decide +kernel) c672tlrl_closed c672tlrr_closed
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trll.values = true := by
  decide +kernel
theorem c672trlr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trlr.values = true := by
  decide +kernel
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c672trll c672trlr (by decide +kernel) c672trll_closed c672trlr_closed
theorem c672trrl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trrl.values = true := by
  decide +kernel
theorem c672trrr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trrr.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c672trrl c672trrr (by decide +kernel) c672trrl_closed c672trrr_closed
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 5109503207
noncomputable def c673tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c00f3033cc000f0330c000000c0c00c300ccc0
noncomputable def c673tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331030c43c31cf0c73fc0ccf00cfc00ff000031
noncomputable def c673tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c673tlll c673tllr
noncomputable def c673tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3203c34cf0d300c8030d03cc43f31cfcc4c30d
noncomputable def c673tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e30fc8cff2c00f80cf233cc800f2303c8ccf2
noncomputable def c673tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c673tlrl c673tlrr
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c673tll c673tlr
noncomputable def c673trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe003fb00fe303fb0f3e330fb033e30cf8cf3e
noncomputable def c673trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33cc0cf3c33ccccf0ffe333fb03fe30ff8cffe
noncomputable def c673trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c673trll c673trlr
noncomputable def c673trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f03f3c0f0cc3c300fcf3cf33f3cffcf300f
noncomputable def c673trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf30f3f33cf33f3ccccfcfc3cc0cfcc33f3ccf
noncomputable def c673trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c673trrl c673trrr
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199742) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c673t⟩
theorem c673tlll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlll.values = true := by
  decide +kernel
theorem c673tllr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tllr.values = true := by
  decide +kernel
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c673tlll c673tllr (by decide +kernel) c673tlll_closed c673tllr_closed
theorem c673tlrl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlrl.values = true := by
  decide +kernel
theorem c673tlrr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlrr.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c673tlrl c673tlrr (by decide +kernel) c673tlrl_closed c673tlrr_closed
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trll.values = true := by
  decide +kernel
theorem c673trlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trlr.values = true := by
  decide +kernel
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c673trll c673trlr (by decide +kernel) c673trll_closed c673trlr_closed
theorem c673trrl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trrl.values = true := by
  decide +kernel
theorem c673trrr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trrr.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c673trrl c673trrr (by decide +kernel) c673trrl_closed c673trrr_closed
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199742) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 5109511207
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3310ccc733c000f0033c0000c40cc00f30030c000000c0c0cc3033cc0
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80cf20f0cb3c32003c8cf0d300c8c30d03cc4030d03c340c32
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccccf333033f8ccfecc0ccc33e03cf8c03e30fcb003e00cf8cf3e
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf3033f30cf0333f330f0fc3f300f3fccc300f0cc3f3f0f
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 5109519207
noncomputable def c675tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f003cc0cf30003c00c30330c00000000c030300ccc0
noncomputable def c675tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc43331cccc40f31cff000031ccf00cfc00ff000331
noncomputable def c675tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c675tlll c675tllr
noncomputable def c675tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c8c33233cc800f233c34c03200c34c30d03c34cc32
noncomputable def c675tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3e300f80c3ec30f8003e333c8c3f233fcb003e
noncomputable def c675tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c675tlrl c675tlrr
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c675tll c675tlr
noncomputable def c675trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffb0cfe333fb03fec03f8c0fe30cfb0f3e33cf80cfe
noncomputable def c675trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf3f33003cf30f30f0cf3c3333ffb3033030cf3333
noncomputable def c675trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c675trll c675trlr
noncomputable def c675trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3c0f0cc3f330f0c03f300fccfcc0ff3cffcc3c0f
noncomputable def c675trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf30f3f33cf33f3ccccf0033cc0cfcc33f3ccf
noncomputable def c675trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c675trrl c675trrr
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c675t⟩
theorem c675tlll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlll.values = true := by
  decide +kernel
theorem c675tllr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tllr.values = true := by
  decide +kernel
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c675tlll c675tllr (by decide +kernel) c675tlll_closed c675tllr_closed
theorem c675tlrl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlrl.values = true := by
  decide +kernel
theorem c675tlrr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlrr.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c675tlrl c675tlrr (by decide +kernel) c675tlrl_closed c675tlrr_closed
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trll.values = true := by
  decide +kernel
theorem c675trlr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trlr.values = true := by
  decide +kernel
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c675trll c675trlr (by decide +kernel) c675trll_closed c675trlr_closed
theorem c675trrl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trrl.values = true := by
  decide +kernel
theorem c675trrr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trrr.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c675trrl c675trrr (by decide +kernel) c675trrl_closed c675trrr_closed
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 5109535207
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c0cf30003c00cf0330c000000c0c00c3003cc0
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf203cf4cf3d300c8033d0ccc7333103cc4c33d
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfe30cf8cf3e033fb003e033c8ccf230fc8c03e
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcfc3cc0cfcc33f330f0c03f300f0cc3c3f0f
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 5109543207
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc433310ff0333c003f033fc000f003cc0cf30030c000000c0c0cc30033c0
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf4c03230cf73ff100cf40f3dccfc73cf10cfc730f103cc430f10f3c43ff1
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff8c3fe033f8cf3e303f8ccfe300f8cff2c00f8ccf2303c80cf230fc8c33e
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3f30cfcfc3cc0cfcf33c330fccc3c300f33ffb3033cc03c3f0f
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 5109551207
noncomputable def c678tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd7662281000eece9ba8ad8c62bcebb3d583ba2bcebb3d587462bcebb3d58000000000228101dcb0674dd587462b0674dd58000ee00019d50000000000010000000cebb31005d97600019d508c62b0674dd58
noncomputable def c678tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xee0000058a000eecebb358a00000000453828aecb0033aed95d9760000038200000ecc4538274631d767a8ad8c631d767a8ad01dd1d767a8ad74631ce9ba8ad8c631ce9ba8ad3ba31d767a8ad000070033aeb9
noncomputable def c678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1049148012603565) c678tll c678tlr
noncomputable def c678trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8c576000195ea3b9760033a6f68c631cebb35ea3ba31cebb35ea74631cebb35ea74576000195ea01dd10674d5ea746310674d5ea745760675d9ae01dd400000ca6b2ed400000ca68c5760675d9ae8c6310674d5ea
noncomputable def c678trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8c62b0675db4f8aecb00000b678c62b0033ab3701dcb0675db4f7462b0675db4f5d97600009a1f000ee00009a2f0000700002717b2ec70000048301dcb0000048300007d76627173ba2b0033ab37
noncomputable def c678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2468910413883126) c678trl c678trr
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 108386718) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x675d0033a00019cebb30674dd76620000200000), (unpackWindows 15 4 5 0x5d9768c576745768c631746313ba3101dd1000ee8aecb8c62b7462b3ba2b01dcb0000700000), c678t⟩
theorem c678tll_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tll.values = true := by
  decide +kernel
theorem c678tlr_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tlr.values = true := by
  decide +kernel
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1049148012603565) c678tll c678tlr (by decide +kernel) c678tll_closed c678tlr_closed
theorem c678trl_closed : every (GhostNGram.checkLocal c678M c678S 3) c678trl.values = true := by
  decide +kernel
theorem c678trr_closed : every (GhostNGram.checkLocal c678M c678S 3) c678trr.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2468910413883126) c678trl c678trr (by decide +kernel) c678trl_closed c678trr_closed
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 3) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 108386718) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 5109559207
noncomputable def c679tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f033cc000f0330c000000c0c00c3003cc0
noncomputable def c679tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc400310ccc43fc0ccf000fc033f033fc0
noncomputable def c679tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c679tlll c679tllr
noncomputable def c679tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8cf3d300c8c33d0fcc73f3100cf40f3d
noncomputable def c679tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8c03e30cf8cff2033c8ccf230fcb003e
noncomputable def c679tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c679tlrl c679tlrr
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c679tll c679tlr
noncomputable def c679trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ffb0cfec03f8c0fe033f8ccfe
noncomputable def c679trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc3cf3cf3cc30f3c3ff8cffecc0cf30f3
noncomputable def c679trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c679trll c679trlr
noncomputable def c679trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3f330f0fc3f300f0ffcf3ff30c03c330f
noncomputable def c679trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3c0fcf33f3cc3cfcc33f3ccf00f3f33cf
noncomputable def c679trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c679trrl c679trrr
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c679t⟩
theorem c679tlll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlll.values = true := by
  decide +kernel
theorem c679tllr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tllr.values = true := by
  decide +kernel
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c679tlll c679tllr (by decide +kernel) c679tlll_closed c679tllr_closed
theorem c679tlrl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlrl.values = true := by
  decide +kernel
theorem c679tlrr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlrr.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c679tlrl c679tlrr (by decide +kernel) c679tlrl_closed c679tlrr_closed
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trll.values = true := by
  decide +kernel
theorem c679trlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trlr.values = true := by
  decide +kernel
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c679trll c679trlr (by decide +kernel) c679trll_closed c679trlr_closed
theorem c679trrl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trrl.values = true := by
  decide +kernel
theorem c679trrr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trrr.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c679trrl c679trrr (by decide +kernel) c679trrl_closed c679trrr_closed
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 5109575207
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf033cc000f0033c0cc3000cc000000c0c00c3003cc0
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03230cf40f3d33cf40f3100cc43331cccc4033d
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f8c33e33cf80cfe30fcb003e303c80cf2333c8c03e
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcfc3cc0cfcc33f330f0c03f300f0cc3c3f0f
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 5109583207
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0000c40fc00cf0333c00ff003cc0cf30030c000000c0c0cc30003c0
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2033c8c03203cf4cf3d003cb3cf100cf40cf1cccc40f310f3c4c33d
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fe33ff8ccfe303f80cfe00ff8c03e30cf8cff200fc8c3f2c00f8cf3e
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3ccf0c33f30cfcf33c3f0fcfc3c330f0c03f300fccc3cc0cf
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 5109591207
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x785071f55c4cb4786141b70d7132d8618506dc35c4cb4000739b70d7132d0000000000021404000001c7d5085010078506dc35c4cb478502db71f55c601e140b01b70d718218502c06dc35c602d82d800001b71600000000000002000000006dc7d5080000073800006dc5800738b01b70d718218502db71f55c60
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1e185c35c4e14200000770d71384e8000785c35c4e14260b6160000006c9800000006dc7d51e0073960000006c9a140b6006dc7d52e0001ce0000002c280000000002147020000007d50851c0902d82c001b71f6186185071f55c4cb400001c001b71f392d82d80000001c08000739b71f54b0a
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 542142917739221805) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1ce2c0000009038502d80006dc35f982d81c0000009038502d800001b2dc8786141b71f54b728618506dc7d52dc8738b60001b70d7e1e185001b70d2dca186185f55c4e14200785001b70d2dc801e185f55c4e14286186170d7138508000785f55c4e1421e18617d5713850a18614006dc34b72
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x102d82c00000186f00738b01b71f615e18502c06dc7d8571e186171f55c413e186185b70d7104f00786171f55c413e186185c7d57104f0078616dc35c413e18502c001b718370001e16dc35c413c00073800002562f00000771f542385cb60b6000002561f1e140b0006dc60dc786185b70d7104f
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924145384983) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 542147589462876482) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x1b71f0006dc71f55c6dc35c00001b6dc7d501b70d71f542000002000000), (unpackWindows 16 4 6 0x8618611e18610078610001e12d82d88502d88618501e18500078500001ce40b60b86140b1e140b00738b000007000000), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 542142917739221805) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 3) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 3) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924145384983) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 3) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 542147589462876482) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 5109599207
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33331000c433310ff0033c0ccf033fc000f003cc0cf30030c000000c0c0cc300c3c0
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcb003e333c8c0f2033c8c3f2300c80f3d33cf4033d0fcc73f3130cf400f2
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf3cf3cc0ccc3fe33ff80cf3c33f8c0fe033f800fe30cf8cf3ec03f8ccfe
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcf00f3f30cfcf33cc3cfcfc3f330f0fc3f300f03fcc300f0cc3cc0cf
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 5112695207
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff13ffc4ccf13f3c4f3f1030c4c0f1000000f00000c4f0f1
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3ec3cfb003ef00fb0c3e003c833f2300c8cc3233cc83ff2
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c33cfccfcffe0fffb3033f0ff833fef03fbccfec0ffb0ffe
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cfccf3cf3ccfcf3033cf0cfcffcc300f0f03ccccf
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
