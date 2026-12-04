import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part054
noncomputable def c543M : Machine 4 := unpackMachine4 21248997587
noncomputable def c543tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f003cc00000030c0cc3033cc0
noncomputable def c543tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff00cfc0f3f000fc0ccf00f3c0fcf030fc0
noncomputable def c543tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c543tllll c543tlllr
noncomputable def c543tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf3303c03cf3003c3ff03ffc0000f0303c
noncomputable def c543tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff003fcc0ff0ff3cf3cf03f3ccfcf3ff3c
noncomputable def c543tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c543tllrl c543tllrr
noncomputable def c543tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c543tlll c543tllr
noncomputable def c543tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff30ffc33ff3f3fc0cff333fc3cff00ffc
noncomputable def c543tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc7303103cc40031cfff0fffcffff30031
noncomputable def c543tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c543tlrll c543tlrlr
noncomputable def c543tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc34300dcc034ff31f3cc43f31cfcc7ff31
noncomputable def c543tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc37cf0d0fc370f0d30c37c30d03c34cf0d
noncomputable def c543tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c543tlrrl c543tlrrr
noncomputable def c543tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c543tlrl c543tlrr
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c543tll c543tlr
noncomputable def c543trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf343ccdffc3430cdcc3373ccd
noncomputable def c543trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0833c2ccf083002cff34ffcdfff34f002
noncomputable def c543trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c543trlll c543trllr
noncomputable def c543trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cfffc20ff0b3fc23ff08c033
noncomputable def c543trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c543trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c543trlrl c543trlrr
noncomputable def c543trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c543trll c543trlr
noncomputable def c543trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcccff3f3fcc0ff3c0fccc3f3f0fcf0ff3
noncomputable def c543trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303fccf3f3ffcffff3300fc00ff
noncomputable def c543trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c543trrll c543trrlr
noncomputable def c543trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ffcfcffff3fc3cffc33fcccfff33ff3cff
noncomputable def c543trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3ffffcfff03fff0fff33ffc3fff
noncomputable def c543trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246783) c543trrrl c543trrrr
noncomputable def c543trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3327) c543trrl c543trrr
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c543t⟩
theorem c543tllll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tllll.values = true := by
  decide +kernel
theorem c543tlllr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlllr.values = true := by
  decide +kernel
theorem c543tlll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c543tllll c543tlllr (by decide +kernel) c543tllll_closed c543tlllr_closed
theorem c543tllrl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tllrl.values = true := by
  decide +kernel
theorem c543tllrr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tllrr.values = true := by
  decide +kernel
theorem c543tllr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c543tllrl c543tllrr (by decide +kernel) c543tllrl_closed c543tllrr_closed
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c543tlll c543tllr (by decide +kernel) c543tlll_closed c543tllr_closed
theorem c543tlrll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlrll.values = true := by
  decide +kernel
theorem c543tlrlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlrlr.values = true := by
  decide +kernel
theorem c543tlrl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c543tlrll c543tlrlr (by decide +kernel) c543tlrll_closed c543tlrlr_closed
theorem c543tlrrl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlrrl.values = true := by
  decide +kernel
theorem c543tlrrr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlrrr.values = true := by
  decide +kernel
theorem c543tlrr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c543tlrrl c543tlrrr (by decide +kernel) c543tlrrl_closed c543tlrrr_closed
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c543tlrl c543tlrr (by decide +kernel) c543tlrl_closed c543tlrr_closed
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trlll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trlll.values = true := by
  decide +kernel
theorem c543trllr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trllr.values = true := by
  decide +kernel
theorem c543trll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c543trlll c543trllr (by decide +kernel) c543trlll_closed c543trllr_closed
theorem c543trlrl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trlrl.values = true := by
  decide +kernel
theorem c543trlrr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trlrr.values = true := by
  decide +kernel
theorem c543trlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c543trlrl c543trlrr (by decide +kernel) c543trlrl_closed c543trlrr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c543trll c543trlr (by decide +kernel) c543trll_closed c543trlr_closed
theorem c543trrll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trrll.values = true := by
  decide +kernel
theorem c543trrlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trrlr.values = true := by
  decide +kernel
theorem c543trrl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c543trrll c543trrlr (by decide +kernel) c543trrll_closed c543trrlr_closed
theorem c543trrrl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trrrl.values = true := by
  decide +kernel
theorem c543trrrr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trrrr.values = true := by
  decide +kernel
theorem c543trrr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246783) c543trrrl c543trrrr (by decide +kernel) c543trrrl_closed c543trrrr_closed
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3327) c543trrl c543trrr (by decide +kernel) c543trrl_closed c543trrr_closed
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 23808997587
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x2281025970000028165f97000002814d6ac34772cdcad6ac019f2cdc026ac34772cdcad6ac34772cdc026ac019f2cdc0000034772ca40012c019f2cdc65f970000689400000000001000259700006894000000000a8944d6ac019f2cdc
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x4b2e500000302bf2e50000030202597000d1e6d4d6b534772665ad6b534772665ad597000d1e6d00009347726654d6b5019f2665ad6b5019f266500135019f2665ad59700006e3d000090000a645026b5019f2665026b534772665
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1360744423648829) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x26b533e59ab34d6b533e59ab30000933e59ab3ab2fc00000b9b0012c00000bab0013533e59ab300000001514834d59701a3b972ad59701a3b9724d597000cf9720000901a3b93202597000cf972ad597000cf972000008ee59483
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x12c000d1ddfab2fc000d1ddf4d6ac01a3bbcbad6ac000cfbcb0012c01a3bbcbad6ac01a3bbcb026ac000cfbcb4b2fc000067c7ab2fc000067c74d6b58ee59ab3001358ee59ab3026b58ee59ab3ad6b58ee59ab34d6ac000cfbcb
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050823515216563) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837770) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x1a3b34772019f2000d1000cf0000a0000600000), (unpackWindows 15 4 5 0xab2fc65f97ad5974d59702597ad6b54d6b5026b500135ad6ac4d6ac026ac0012c0000900000), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 3) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 3) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 3) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1360744423648829) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 3) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 3) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 3) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050823515216563) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 3) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837770) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 25088997587
noncomputable def c545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c4c3c000003cc0f3c3c
noncomputable def c545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc02f008fcdf034ccdf337fcd
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c545tll c545tlr
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03f3fcfff30fcf0f333cfcf3cfcc0ff
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tll.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tlr.values = true := by
  decide +kernel
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 21249061587
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e5b38ce39009699f38e46e5a67ce390096ce338e4000138cee9009680067d400000000400000000a794000067cee91b9680067d4
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25a033f3372dc99f36c54b7338cdb172dcce336c5cb720019af4004800a6bd6e5a0002a640968000aa94b720019af52dc99f36c5
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53d20d2da8000302cb6a0000c08002800050a6e5b19c733400499f36dd025af9c7335b96be71ccd025b19c7334004ce336dd
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb7319c66df2dcbe719b7001319c66dd2dcc6719b7cb72033e6dc004be719b7000119dd20c00480cf9b74b72033e6dd2dcbe719b7
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65500291) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895826259149) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9c6667ce338be71019e00280030000), (unpackWindows 6 3 5 0x32dca5b96e5a04b40048000), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65500291) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895826259149) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 22529061587
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d0c3f7f0310c0f4f03dfc0f0003100000003c3c0f0f031
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff002003cc30ff3cff7f3fdfc3f403fd0cff43002
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 25089061587
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff4c3df0f4cfdf0f0031000003c30f3c31
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0ff300bc0203cccff
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 8449069587
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3080f33c08c02f00bf0230f4f3c00c403c000030030f0f3d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 9729069587
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc433c000003c30f0f3c
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc203cff02300bc023c08cc2
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 11009069587
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3080f33c0bc020c0bf023cf403130f4c3c000003c3cf0c02
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 21249069587
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40310cc4c3d30f033c00003c000f0f3c
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f0bfc203cccc2f008f02fc0bcc2
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 23809069587
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f4c3c000030000f0f3c
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc203cfcc2f008f02fc083c2
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 9729077587
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf4f33d3c0f7f03d00cf40031fc0c4f03c00000003cfc0f0303d
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33cf0f3fc3cc30cffc0cc00f30c00bf0023c0cc30f3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 21249077587
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc3cff0f0fcfc3f003fc3c0f3f03c000000fc0000f00f3c
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd0cff40f310c0f43f3dffff0003103ff03ffc3fff3f031
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f303fccf033003cc0cf3fc00833c20fff7fffd0c0083fc2
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc30ff3c3fcf3ff
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 22529077587
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fdfc0c4303d00ff7f03c00000003c3c0f00031
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc30ff3c3fcf033fcff43002fc00800f3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 25089077587
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d33f4ffdf0f0031000003c30f3c31
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc0f30fcccff
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 772301587
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3dc3f33fc000003cc0f0031
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfce03cccf3fff4c02f3f43fd3ff4cce
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 775501587
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7c3d03f703d3fc7ff130f43f133c7cf100c400000f303cc0c73f1
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3ff3bcce3f380f3f03bffd300b3fdf3f43fd3ff4cce
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 807501587
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccfe3ffbffd0ff4ffd3008cfdf0f40fd0fc400000f003130f7cfd
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 8516165587
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c3c3cf0031cc030c000030000c0003c
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cff02300bc023c0bcc2
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 9796165587
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc433c3cf0031c30003c0003000cc00c3c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e3c380f3fc08cc2300bc023c0bcc2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 11076165587
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f3c00c4c31c30003c0003000cc00c3c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cff02f0083023c0bcc2
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 21316165587
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4f3c30f033c00c43c0cf033000003000c30003c
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffff08c0e3c38cc2f308f02300bc02fc08fc2
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 23876165587
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c403c30f0f3ccc030c000030000c033c0
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fffc23038f0efc0bcc2300bc023c083c2
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 839365587
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0380f3c3cf031300b03c000003c00c4c0e
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 842573587
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f000d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 842581587
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f000d
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 842589587
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0023008c0e00c400d0000c0000f0002
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 842597587
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc02303803300c400d0000c0000f3002
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 842613587
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f000d
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 842621587
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f000d
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 842629587
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0023008c0e00c400d0000c0000f0002
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 842637587
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc02303803300c400d0000c0000f3002
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 842653587
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f003d
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 842669587
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f003d
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 842693587
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cf00310cc40c00000c003c0003c
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c3b0c2300b3023c08cc2
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 842701587
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0023008c0e00c40f10000c0000f003d
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 842709587
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0e3c380c2cc08f02c30b00200c403d3c00000300030000f0c02
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 842717587
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f003d
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 845765587
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3f03b033c3cf031300b03c000003c00c4c0e
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 868181587
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3f0f8c0230f80f33034031c0c403c0003c00c0f3c0d
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 868189587
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80f3000b00230080310037c000000c0000f0c0d
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 868197587
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cf03330fbc3e03cfc0dc0c4c0dc0f0000f00003c00c4c02
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 868213587
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0230f80310003c0000f0c0d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 868221587
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33034c0230f80310003c0000f000d
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 868229587
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80f30008c0200f80310037c000000c0000f0c0d
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 8551365587
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc7cf1fcf0031f0c7c3c0cf003c000030030f0f3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcf80f3033cc3ef0fbf02f008f02f308f3e
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 11111365587
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008cf1f0c7f31f3c4f3cfcf0c3c000003cf0f0031
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcf80f3033fc3e0cfbcc23c0bf0230f8f3e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 12391365587
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3308f02fc08c02fcc7cf1f0080313cf3f3cf0f000000f0c3c0cf3c31
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f0ccc0f3fcf8c3ef0f8f3e00ccc0f
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 8554565587
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f3f308f02fc08c3e3008f3c00c403c000030030f3c02
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 9834565587
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080310cc433c000003c30f0f3c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cfcc23c0bf023308c3e
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 11114565587
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f3f308f02fc08c3ef0080313008c3c000003c3cf0302
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 21354565587
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080310cc4c0230f033c00003c000f0f3c
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8f3e03ccfc2fc08cc2f30bfc2
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 23914565587
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080313008c3c000030000f0f3c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03cffc2fc0bcc20f08c3e
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 8557765587
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f02fcf0031300bc3c0cf003c000030030f0f3c
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cfcf3033ff3ef0cfc3ef308c3e3cfbf33
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 11117765587
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02f308302300bc023c08f3cfcf0c3c000003cf0f0031
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cfcf3033fc33fcccf3ef0f833efcf80f3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 21357765587
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff0f3cfcf0cfc30f3c3c00003c000f033c
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bf02330bcc2300bc02fff00310cc4f02
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303ccffefffbc33fcf8cfe30fbc3e3cfbcfe
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcfff3f0fccff
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 23917765587
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023cf3f3c00c4c3c000030000f3c3c
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f83c23c0bf02f30bfc2
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fcccffe33fbcfe0ffbffe
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 3456965587
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc3cccf3f3cf031300b03c000003c00c40f3
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 4736973587
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f000d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 4736981587
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f000d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 4736989587
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f00230080f300c400d0000c0000f0002
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 4736997587
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037031003700d00f303c0000c00f000031
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f0f333cfcf330cfc333008033c0cc0f3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 4737013587
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f000d
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 4737021587
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f000d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 4737029587
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f00230080f300c400d0000c0000f0002
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 4737037587
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x20034c0df03403c0000c00f000031
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc33300803330cc0f3
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 4737053587
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f003d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 4737069587
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f003d
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 4737077587
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f30cf002300bc3330f403100f7c000000c0000f3c3d
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 4737093587
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cf00310cc40c00000c003c0003c
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303f0c2300b3023c08cc2
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 4737109587
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303c0c2cc08f02c30b00200c403d3c00000300030000f0c02
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 4737117587
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f003d
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 9857061587
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c310cc4f310cf0f3c000003c30f0031
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3ccc2f008f02fc0bcc2
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 11175365587
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230c4f313008f3c000003c30f0031
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c03e3c0bf02f3080f3
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 16257093587
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4ffcfff3c31f3f00fc33f0c3c000003cf0f03fc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcfc0203cfffdf3f4ffd3008c3f
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 17562565587
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff0038c0e03cc0023008c3c000003c00c7c02
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 17594565587
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f0230f0f3c000030000f0031
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03ccc3f3cfcf3e0f0bfc230f80fe
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 22657061587
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f430fd0c0f4f03dfc0f400313c0c4f03c00000003cfc0f3f031
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff003cc303f0c3fff3fd0c00833fdfc3f403fd3cff7f002
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 23965765587
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f020308031000030000f0c02
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f333cfc3f
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 23978565587
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f0230f0f3c000030000f0031
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03ccc3f3cfcf3e0f0bfc230f80fe
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1092173587
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fccff00fc000003cc0f30fc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fccfce0f34c0233380f3
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1092181587
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf30f34c0233383f1003703c000003c00c40cd
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1092189587
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333ccc020338cce00c43f1000003cc0f03cd
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1092213587
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70fccff303c000030000f333c
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cccce0f34c023c08fce
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1092221587
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73fc00c43310cf333c000003cc0f30fc
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f380f333ccfc23008f023308cce
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1092229587
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc73fc00c733c000003cc0f30fc
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cccce30083023c08fce
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1092269587
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc0233380f300c43f1000003cc0f03fd
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1092293587
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc70fccff0031c0f033c00003c000f333c
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfce03cccf33308fc20ff4c023c08cce
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1092301587
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33f38c0233380f30fc73fc00c703c000003cc3f03fd
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1092309587
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3f33fc00c703c000030000f333c
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cccce3008f020f08fce
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1092317587
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f33f38c0233380f30fc73fc00c703c000003cc3f03fd
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1095373587
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3700dc334ff10fc73f1ffc40310ff33fc03f000000f303cc3f3031
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cf0f333cc3f3ff3bcce3f38c023f37fcd33380f3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1095381587
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd3fc7ff100370310fc703c000003c00c73f1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcce03cf0f3ff34c020f373cd3f34cce
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1095413587
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf00d3008cce00c43f10000c0000f000d
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1095429587
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0233383f1000003c00c700d
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1095437587
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f1033c4ccf133cc4cc3130cc4c0f1000c4c33c33cf0c03c00000003c330f0c031
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00b3c020c00803cd30f3730020333400cd30334c30d30034cc0d33c34cccd
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33b3cce0c3383f0ecfc3b30ce0cc3b300ecf03b3cc2cfc0b30c2ccf0b330e
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf3cf30c3cf3f33003cf30f303ccc3333ccccf3c33cc0cc3c3300ccc3f33
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1095453587
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300f430020c3380031000033000000f003f1
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1095469587
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73f13fc7ff100c7031000003cc0f03f1
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf33008ccecff4ffdfff7cce
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1095493587
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc23338c020cf733d3c083f100c433100f00000300cc00cf303d
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 1095501587
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc3f4ff10fc73f1ffc703133c703c000003c00c7cf1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f33f3bfcec3cfc0e333bffdcff4ffd300bcce
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1095509587
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380f33008f0233083f1c0f433c000003c00c733d
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1095517587
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f33f38c0233380f30ff703dc3f4031000003c0fc73fd
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 2378565587
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00cf3003830023c00830ce00fc400310c0c4003c00000c0000c0f30002
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 4938565587
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c30ce003cc000e0c008f0023003800020c0c403f10c0f0000030000003c000c70002
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 8778565587
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc70002000c43031030c4003c0c0f0cc0000000c00000c000c3c
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30033cc00e3303830ce3f00b03023c00b0c020f0083302
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 10058565587
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00b00020c00803310c0c43c3100fc4033c0c0f03c3c30c00000030000cc00000f00031
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00f3033cc30ce33038c30e0f3383cc20c30b0cc23cc083c023f00b0302c0308c00e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 11338565587
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300020c00800310c0c403f133000003c00000c00003000303c
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc0e0c33800f300c0b0302c30083c023f008c00e
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 15178565587
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00ff3003830023c00830ce00fc400310c0c4003c00000c0000c0f30002
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 21578565587
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00803f1c00083c31000c4303103cc43c3c000f0303c33c00000030000cc0000f000f3c
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff003cc0cf30c338cc0e33c383cce0cf08ff02c0f08fc02c30083c02c3c08c00e
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 22858565587
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00ff3003830023c00830ce00fc400310c0c4003c00000c0000c0f30002
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 24138565587
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc70002000c43031030c4003c0c0f0cc0000000c00003c000c3c
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00ff30038cc0e0c33b0f020fc083c023c00b0c023f00803c2
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 3661765587
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc4f3f130fc7c3f10cfc7003100fc7003c00000003c000c703f1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003f00f3303cfc0f33c33bf0ce0c00830cecc33800f3
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 4941765587
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc700020c3c4f0f1fc3c400310c0c4003c00000c0000c0f000f1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c00cf300cfc033003cff00e0c338300e3c008000e3c0380033
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 10061765587
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0230c43310fc433c000003c30f0031
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3ccce3c0bf0233080f3
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 11341765587
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce03cc3f1000003c00c4c02
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 24141765587
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f3308cce03cc3f1300833c000003c00c4f02
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 8804165587
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccf3008f0233fbf3c00c7c3c000003c0cf03f1
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 15204165587
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3008cfe03cc031000003cf0f03f1
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 21604165587
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff3ff8c0233f80f300c43fcfff3c3c000003cf3f03f1
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 24164165587
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cfc3ff3ffcf0f3f3c000030000f0cfc
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0f333fc3ff33f83fe3008f020f08ffe
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 25444165587
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff03cccfe3ff83f30fc7ffc00c7c3c000003cf3f0c02
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1127381587
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340cd3fc7ff100370310fc703c000003c00c73f1
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcfe03cf0f3ff34c020f373cd3f34cfe
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1127389587
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f80f3c00bc0d0008c0200340310fc7c000000c0000f0c0d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1127421587
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0d3008cfe0fc400d000003c00c4c0d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1127453587
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3d3008cfe00c43f10003c0000f0c3d
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 1127501587
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff80f33008ffdfff4cfef3f7c3d33f4031000003c0fc43fd
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 1127509587
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0233f83f1000003c00c7c3d
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 6250565587
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c4c0f1000c70031003c7303c3c0f3003c00000003c0c0f3f03c
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc008303efcfc430023c00833f1ccfc4c3f100fc703f1f0fc4f3f1
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cfc0f3c00cc00f3c03ccf0fefc3f830fe3c0fbf03ecc3f80033
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33fc0cf0c33f30cf0033f00cfc003cc00ff003cc0cf
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 8810565587
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13008f3cfcf003130f3c3c000030000f033c
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccff0fbf3e3c0bf02f308cfe
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 11370565587
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00830200c43f1300833c3cf0c3c000003cf0f3f3c
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33f80f3033c33e3cfbcc2fc08cc2f0fbf3e
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 12650565587
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3efc0bcc2f0083f13008f0200c4f3cfcf0c3c000003cf0f00f1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c33303cccfe3cfbf3e00ccc0f
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 15210565587
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03cfc3e33f80ff30080310fc4c3c000003cf0f3c02
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 17770565587
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33f8c3ef0f80f330080310fc4c3c000003cf0f3c02
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 21610565587
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0cf0f3cfcf0c3c00003c000f3c3c
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c083f1fff00310cc4c02
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfef3fbc3ef308fc2ff0bf3e
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f303ffcff
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 24170565587
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf02fc08c0200c43f1f00bc3c3cf003c000030030f3f3c
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0f33ffbffe03fccfef3fbc3e0f0bfc2fcf83fe
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 25450565587
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c02f00bc3ef0f0031000003c30f03f1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0ff3ffbffe03cccff
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 8813765587
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f033c0f33c08cfef03c0310fc403c000030030f0c02
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 21613765587
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080310cc43f10cf0cfc00003c000f0ffc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3ff3fc3ff3ff80f33308fc233fbc3f
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 24173765587
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfe03cc3f1000003c00c4c02
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 25453765587
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff8c0233f8031000003c0fc40f3
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part054
