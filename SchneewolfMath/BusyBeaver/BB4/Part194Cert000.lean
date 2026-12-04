import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c0M : Machine 4 := unpackMachine4 1935237
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c4ccd00c300c03c7ccd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 94735257
noncomputable def c1tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x73651be6f4000466f9bd000111be6f4007946f9bd072a51be6f400790071bd072a401c6f40077000050c00000000601cd70000180729c0001431cd90071bd0
noncomputable def c1tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cd766f955c3b940000a05cd746f955c01dd9be5571ca766f955c735c01c557007746f955c72a59be6f41cd966f9bd0729c01c5571ca746f955c
noncomputable def c1tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32588667856) c1tlll c1tllr
noncomputable def c1tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38df324ee50e37cc96b9a000e2e54e500037456b94000dd140005f37ca13b9a000e2e54e680007150000000ca04ee68000715000e000dc554e680038b9
noncomputable def c1tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14e6df37cc96b9b7cdf3254e55f37cc96b957cdf324ee6df37cc96b9a38df324003df37cc96b9438df324ee68e37cc9539a38df324ee55f37cc9
noncomputable def c1tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435876162761) c1tlrl c1tlrr
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861254785) c1tll c1tlr
noncomputable def c1trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x539b7cddd95ae6df3776553957cddd95ae55f377653b9b7cddd95ae68e37765000f7cddd94ee68e37765539438ddd95ae50e37765539a38ddd94ee55f37765
noncomputable def c1trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca766f96aa735d9be5aa9ca746f96aa735d1be5aa807766f96aa01dc0015aa9ca700056aa00019be4e0800046f9a1e00019be687807746f96aa
noncomputable def c1trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1trll c1trlr
noncomputable def c1trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e3493b3b9438d24edca766f9a36735d9be68d80005f34403729d1be68d9cd746f9a36729c01c68d9cd70071a3601dd1be68d807766f9a36
noncomputable def c1trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14e6df3493b6b9b7cd24ed4e55f3493b6b957cd24ecee6df3493b6b9a38d24ec003df3493b6b9438d24ecee68e3493b539a38d24ecee55f3493b
noncomputable def c1trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435876149563) c1trrl c1trrr
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944284726) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023559300965) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be637cdf371c6e01c40018000), (unpackWindows 11 3 5 0xe6b9ca700ee6b9aa734ee6b5ca539477280038000), c1t⟩
theorem c1tlll_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tlll.values = true := by
  decide +kernel
theorem c1tllr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tllr.values = true := by
  decide +kernel
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32588667856) c1tlll c1tllr (by decide +kernel) c1tlll_closed c1tllr_closed
theorem c1tlrl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tlrl.values = true := by
  decide +kernel
theorem c1tlrr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tlrr.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435876162761) c1tlrl c1tlrr (by decide +kernel) c1tlrl_closed c1tlrr_closed
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861254785) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trll_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trll.values = true := by
  decide +kernel
theorem c1trlr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trlr.values = true := by
  decide +kernel
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1trll c1trlr (by decide +kernel) c1trll_closed c1trlr_closed
theorem c1trrl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trrl.values = true := by
  decide +kernel
theorem c1trrr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trrr.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435876149563) c1trrl c1trrr (by decide +kernel) c1trrl_closed c1trrr_closed
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944284726) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023559300965) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 158735257
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc703f1c03c430f1cc3c7c0ccc00c4c00c000c0c0303033000f1
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2f03cb33cd3cf37f3cd0c33730cdf0fc7000dcc03433cd
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff2fffcbcff20ffcb3ff203fcb0ff2c0fc8c3f2f0fc8cff2
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff03ffc0fcf030fc0f3f0303c0f0f03c0f38c3cef0f38cf03
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 222735257
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c3c730f1cc0370031000c0c0303003000f1
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0c0f030fc0c03ce303c803f230fc8c3ce
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 414735257
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x735d1cc73600d70071cd8735c01c73600d74731cd801dc000143007746c850c00000000601cd7000018000011b2060000046d2a1c
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68e398b93b9438db684ee56636da13b9a000e2e400380037150000000ca0400059032813b9a0001c54003d903715
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394369) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653823b9a38d9db4006e63676d3b9b98d9db400a6636dc9001b98e62e4ee6e6398b9002838db7240068e3676d
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e63693b00011b6db480006636403000e38da4ec0004731b3601dc0015aa807746db6aa01dc01c6cd80774731b36
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33969026) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023961962681) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x331c8e39cc6c38da39880718d91640c0018000), (unpackWindows 5 3 5 0xee3b9a00340038000), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394369) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33969026) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023961962681) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 478735257
noncomputable def c5tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3d61800e7afd86d61800e7afd801e1800e7afd8ac1b00000374c0001800e7afd88361800e7afd8000f00000040c6c1b00000040c3c1b00000018000000000001806c1ca000001806c1b0000001803c1b00000374c
noncomputable def c5tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8360d0000081500007000038158360e0000050d8360800000281000000000328101e0d000008156d6b000e7a47cad6b000e7a47c836b000e7a47c000f000e7a47c01eb000e7a47c3d6b000e7a47c01e0800000281
noncomputable def c5tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050148349849560) c5tlll c5tllr
noncomputable def c5tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8360d000039c18360d0000384dad6b01cf56c353d6b01cf56c356d6b01cf56c3501e0d000039c1ac1b01cf56c3501eb01cf56c353c1b01cf56c358360e000039a9000f01cf56c356c1b01cf56c35836b01cf56c35
noncomputable def c5tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xf01cf5f9e13c1b01cf5f9e16d6b51cf5f84dad6b51cf5f84d000001cf5f9e101eb51cf5f84d836b51cf5f84d6c1b51cf5f84d000f51cf5f84d3c1b51cf5f84dac1b51cf5f84d3d6b51cf5f84d
noncomputable def c5tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30550653005) c5tlrl c5tlrr
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 485846045) c5tll c5tlr
noncomputable def c5trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3d60d000738756d60d00073875ad60800073ee93d60800073ee96d60800073ee901e0d000738756d6b01cf5f9e1ad6b01cf5f9e1836b01cf5f9e1ac1b01cf5f9e101eb01cf5f9e13d6b01cf5f9e101e0800073ee9
noncomputable def c5trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xad6b000e7d6a2000f000073d363d6b000e7d6a201eb000e7d6a2836b000e7d6a26d6b000e7d6a26c1b0000056a2ac1b0000056a2000f0000056a20000000065382000009ebf33823c1b0000056a2000f000e7d6a2
noncomputable def c5trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050101090498677) c5trll c5trlr
noncomputable def c5trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xf59ebf3ac23c1b59ebf3ac26d60d9ebf3ac28360d9ebf3ac23d60d9ebf3ac2ad60d9ebf3ac2ac1b0000736ba000079ebf3ac23c1b0000736ba6c1b000073d36ac1b000073d366c1b0000736ba01e0d9ebf3ac2
noncomputable def c5trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x6d60d00e7ab43ad60d00e7ab4301e0d00e7ab438360d00e7ab433d60d00e7ab436d6b59ebf3ac2ad6b59ebf3ac2836b59ebf3ac2ac1b59ebf3ac201eb59ebf3ac23d6b59ebf3ac20000700e7ab43
noncomputable def c5trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1901835656837826) c5trrl c5trrr
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1057386589011254) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1901812004551137) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1cf5f00e7a000730000300000), (unpackWindows 26 4 5 0xad6b56d6b53d6b5836b501eb5ac1b56c1b53c1b5000f5ad6b06d6b03d6b0836b001eb0ac1b06c1b03c1b0000f08360ead60d6d60d3d60d8360d01e0d0000700000), c5t⟩
theorem c5tlll_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tlll.values = true := by
  decide +kernel
theorem c5tllr_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tllr.values = true := by
  decide +kernel
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050148349849560) c5tlll c5tllr (by decide +kernel) c5tlll_closed c5tllr_closed
theorem c5tlrl_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tlrl.values = true := by
  decide +kernel
theorem c5tlrr_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tlrr.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30550653005) c5tlrl c5tlrr (by decide +kernel) c5tlrl_closed c5tlrr_closed
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 485846045) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trll_closed : every (GhostNGram.checkLocal c5M c5S 3) c5trll.values = true := by
  decide +kernel
theorem c5trlr_closed : every (GhostNGram.checkLocal c5M c5S 3) c5trlr.values = true := by
  decide +kernel
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 3) c5trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050101090498677) c5trll c5trlr (by decide +kernel) c5trll_closed c5trlr_closed
theorem c5trrl_closed : every (GhostNGram.checkLocal c5M c5S 3) c5trrl.values = true := by
  decide +kernel
theorem c5trrr_closed : every (GhostNGram.checkLocal c5M c5S 3) c5trrr.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 3) c5trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1901835656837826) c5trrl c5trrr (by decide +kernel) c5trrl_closed c5trrr_closed
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 3) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1057386589011254) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 3) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1901812004551137) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 542735257
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9a000e2e40038003715000f4952e84003d2f4ba13b940000a04000000328100000000601cd7000018001dc0001430ee68000715
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe38d24ec0770071a360001495100c00052f440300012a5e8780005e97a1e00012a20e080005e8838200011a4a87807700056aa
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e97952f4bd292a0e348d2401c40018000), (unpackWindows 4 3 5 0x1dc77340038000), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 734735257
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f30c00c00f3303ccccfc0f3f0000c0c0300cfc0000c
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd0c037300d0033430f1c00c400f1c03c730f1
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f2c03c8c0f233f343fcdcc3340fcdc3f373fcd
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33c3ccccf330fcccc3ce30fc803cec0f380f33
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 862735257
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cd303c830cdcc3c7300d3c3370031003c4c00c000c0c030f003030f1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff3303ccc3f33cfccc03ce30f38f3f200fc833f2fcfcbc3ce
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1054735257
noncomputable def c9tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82a13c56cf00004f15b3c01e13c56cf20a84f1553403e13c55aa20f84f156a883e13c554d00784f156a801e13c254300004f15b1c01e00001430000000018083e000006000004f0918082a000014320a84f156a8
noncomputable def c9tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c1e000205400000032810001848ca04f05000028103e156cd5b20f855b356c54140000a040f8007356c05b956cf78216e55b3de085b801cf7820f84f15b3c82b801cf78016e0073de082b956cf7820f8007356c
noncomputable def c9tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66654919484) c9tlll c9tllr
noncomputable def c9tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7c14000e135507e2ad9c17c1f8ab6704007e2ad9c154158ab6705f0562ad9c13c1f8ab6704003e2ad9c1541e000e705f0780039c13c14d9e38940038003815000f848e054f050e78e253c1e000e704f0562ad9c1
noncomputable def c9tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf0b0e78e557c1439e395400b0e78e557c1ed9ee134f07b67b84d541ed9ee1355050e78e557c1e39ee134f078e7b84d541e39ee135f07e2ad84d3c1f8ab6135507e2ad84d001e39ee134007b67b84d
noncomputable def c9tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131749427277) c9tlrl c9tlrr
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445122279445) c9tll c9tlr
noncomputable def c9trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5414d9ee7c5f0b0e7b9f13c14d9ee7c4f0b0e7b9f17c1439ee7c400b0e7b9f1542c39ee7c4f050e7b9f1542cd9e3955f0b3678e55002cd9e3955f0b0e78e555414d9e3955f053678e553c2cd9e39555050e7b9f1
noncomputable def c9trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a84f737aa83e156cdea80784f737aa82a156cdeaa0a800057aa01e156cdea80f855b37aa000156cf078000006538200009194e0950b367b9f1002cd9ee7c4f0b367b9f17c2cd9ee7c407800057aa
noncomputable def c9trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131703085553) c9trll c9trlr
noncomputable def c9trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd9e120c0f84f737da83e13dcdf680784f737da83e156cf0f80004f737da82a13dcdf6a0a855b3c3e000156cf0f807855b3c3e03e001cf0fa0f84f737aa01e001cf0fa0a80073c3e83e001cf0f80f855b3c3e
noncomputable def c9trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f07b678ac33c1ed9e2b0d507b678ac37c14d9e2b0cf053678ac35414d9e2b0c007b678ac37c1e39e2b0cf078e78ac3541e39e2b0df050e78ac33c1439e2b0d5050e78ac3001e39e2b0c003b678ac3
noncomputable def c9trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954698435) c9trrl c9trrr
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66655303594) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1446076976725) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cf639edb3c0e789e2b56cc039e2ad9e13848c0018000), (unpackWindows 17 3 5 0x3e16542c785800b41f003e105400783e0f541e783c007be0a541478280038000), c9t⟩
theorem c9tlll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlll.values = true := by
  decide +kernel
theorem c9tllr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tllr.values = true := by
  decide +kernel
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66654919484) c9tlll c9tllr (by decide +kernel) c9tlll_closed c9tllr_closed
theorem c9tlrl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlrl.values = true := by
  decide +kernel
theorem c9tlrr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlrr.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131749427277) c9tlrl c9tlrr (by decide +kernel) c9tlrl_closed c9tlrr_closed
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445122279445) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trll.values = true := by
  decide +kernel
theorem c9trlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trlr.values = true := by
  decide +kernel
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131703085553) c9trll c9trlr (by decide +kernel) c9trll_closed c9trlr_closed
theorem c9trrl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trrl.values = true := by
  decide +kernel
theorem c9trrr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trrr.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954698435) c9trrl c9trrr (by decide +kernel) c9trrl_closed c9trrr_closed
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66655303594) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1446076976725) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1118735257
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32813c100000a05b04000028185ac39e3951b0b0e78e5405ac39e3952d6b0e78e54002c39e39520d8000040cb360000dd320d80000180000000006020e5000018001e00001030f0b0e78e54
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85ad3c56cd6d6b4f15b356c2d3c56cd400b4f15b353c2d3c56cd416b4f15b3583613c56cd5b0700039a901e13c56cd400380038153c1a0002055b06800081500013c56c76cd84f15b35
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857304921357) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e001cf0da0d80073c3683600015a88000006538201e00015a8acd800056a2859a01ce1b6d6e0073de1059a01ce1b416e0073de16c1a000e705b06800384d85b801cf786d66807386d
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x859a39e2b0ed668e78ac36c1a39e2b0c0038e78ac33c1a39e2b0c1668e78ac385ac39edbc9b0b0e7b6f205ac39edbc800b0e7b6f2836001cdaeacd800736ba3c2c39edbcad6b0e7b6f2
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3081639509046) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032536996289) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf001cc0018000), (unpackWindows 17 3 5 0x5ad685ac0b59b0b1e16002d66c20d800f06c1d6b3616682cd6c1a78340038000), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857304921357) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3081639509046) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032536996289) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1182735257
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf78d3094003d274c25000e000dc5400000032813b9a0001c540038e34c2501f11a4ef4007c46f1bd001f13bc6f40077000050c00000000601cd7000018001f001c6f40ee50000281
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x149d120c0038e349bb01dc01c68d80004693a1e01dc0015aa80005e3448300011bc6878000468938200013a24e08003d2778e1000e38de384003de378e100000194e080004ef1a1e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947061433) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa4ef78dc71bd274bc6838d2349cef18de201c40018000), (unpackWindows 4 3 5 0x1dc77340038000), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947061433) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 126735257
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334300dcc03430f1003c700f1cc3c40031c0f30c3cc300300030300c0000c00f330031
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0c0fc3c0ff8c3fec3f0cc3f200fcb03f2c03c830cdcc33400f2303c803fe
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 190735257
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33730cd0003430f1cc3c7300d003c700ccc00c4c00c000c0c0300033300f1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3c3f0cc3fe03f0ccfc300ffb03f230fc8c0f2c0f34c3cd00fcb03fe
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 254735257
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0c0fc30ff0c03fe303c803f230ffb300d0c3c730f1c00c40030300c0c00c003c430cd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 446735257
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e13cd1ba20f84f346e803e146cf5900f80073d6483e001cf5920f851b3d6400013cd2c721a8000050c01e13ca14300004f28180000000006020f8000018001e000014321a84f34534
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c1f9a36707507e68d9c1d41e000e704f053679ea13c1e000e704007e68d9c1000f940e0575078000815000e000e0540006503281d4140000a0400000032813c1e0002054f050e79ea1
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032134328961) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8194e0807800057aad41ed9e61d4007b6798753c1ed9e61d400000653823c1e39e61d400b3679ed1001e39e61d400b0e79ed17c359a361375050e79ed1d414d9e7b475078e79875
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b679a437c34d9e690c0038e79a4300013cf5f6800036794037c3439e690c00051b3cbe01e146cf2f80780073cbe01e13cf5eaa1a84f3d7aa86a001cf2fa1a851b3cbe
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2312839911338) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133793454157) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b3c8e799e6946cc039e68d9e51940c0018000), (unpackWindows 10 3 5 0x1f0d435083e007c00786a0f3c1e003c0038000), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032134328961) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2312839911338) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133793454157) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 510735257
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x456039ed1f000c0e7bfd8473039eff600780e7b47c01e000010338d8000040c000000006038e500001808360000060208e000374c
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x208e4f76c35000e000e0540004f76c1d471c000e6a4f0680008156c100000a040000003281471c0001435b068000815
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1031865893505) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6538282393dfe784f040073e6dac1001cf9b608acf7f84d6c1a000e7051c6800384d000f3dfe1340004f7f9e1
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11c68e7bb433c11bfcebcab046ff3af2000e39eed0f8d80073db601e00015a8b8d800056a201e001cf6da08e00736ba
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117388162) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032536996289) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4f7f1cf601cc0018000), (unpackWindows 13 3 5 0x411c822a8ac38d800f0471c8e35b069e0dac1078200038000), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1031865893505) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117388162) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032536996289) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 574735257
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9a000e2e40038003715000f5956e84003d6f5ba13b940000a04000000328100000000601cd7000018001dc0001430ee68000715
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe38d64ec0770071ab60001595500c00056f540300012adea780005eb7a9e00012aa0e080005ea838200011acaa7807700056aa
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5eb7956f5bd6b2a8e358d6401c40018000), (unpackWindows 4 3 5 0x1dc77340038000), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 766735257
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4f3ccfcf3000313003033cc000c0c030c003333cc
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd30337c0cd0c334300dc03c430f1cc3c7300d
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fe30fcbc3f200ff803f2c03c8c0f2f03cb03f2
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f0ff80ff3c3fcfcff3
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 830735257
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1c00c400f1c03c4c0cc000c0c03030033c0cc
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf3730cdc0037300d0c33433cd
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ff8c3f2f03c803f2c0fcbc3f2
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
