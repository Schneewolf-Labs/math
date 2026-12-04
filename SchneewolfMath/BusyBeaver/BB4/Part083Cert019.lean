import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c2147M : Machine 4 := unpackMachine4 8521479207
noncomputable def c2147tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e6ce9c102607b399340000002281026000098540049ece9c100287cd9cc009867367300000000040009800f673002607cd9cc000a6736730
noncomputable def c2147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8316001f368004804581e0013674e07800059d3a2683160000e08000004538202619b3993400a66ce64d00019b3a74400059d3382
noncomputable def c2147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2716657229) c2147tll c2147tlr
noncomputable def c2147trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13060007b2f4c1803e6cbc00008a74830000e99d20d306000058ba3167ce736a0c5e739cda831603e736a8c580f9cda83167ce736a8c5e739cda
noncomputable def c2147trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5199cd96ed3061f365bb05187cd96ed30667365bb05199ce6cbd30600f65bb4c187ce6cbc1461f39b2f4c199ce6cbc14600f65bb
noncomputable def c2147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87510981423) c2147trl c2147trr
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801795103962) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x67393e7203e739b1f3601ed674f3671ece000e01140010000), (unpackWindows 6 3 5 0xa0130051898300048000), c2147t⟩
theorem c2147tll_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tll.values = true := by
  decide +kernel
theorem c2147tlr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tlr.values = true := by
  decide +kernel
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2716657229) c2147tll c2147tlr (by decide +kernel) c2147tll_closed c2147tlr_closed
theorem c2147trl_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147trl.values = true := by
  decide +kernel
theorem c2147trr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147trr.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87510981423) c2147trl c2147trr (by decide +kernel) c2147trl_closed c2147trr_closed
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801795103962) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 21321479207
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd4120000e0a4c58000382002c7cb9956ccb1f2e655b3167cbaba4099000261562f400020758bd00f97400000000040009900f973000000008a040049f2eac9
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x59803e56ed96600f95bb4c98000162d7a80007ca74c98001f2becc58007d665ea0000120c16665d5b2e0012011647800065d5b2665999756cb800008a7483
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7c9f2e000e01140010000), (unpackWindows 11 3 5 0xc5eaccb00160264bd4196602cc4c99662c0048000), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 841495207
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f2333800d0000c0000c700d
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 841503207
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c80ce333800d000003130c700d
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 8521511207
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f233383f3c03730d000030000c4c32
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 21321511207
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f383f303c8c323cc8ccec33700dcc3403100003c00cc73cd
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 841535207
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3f3003c830ce000c40000cc000c03d
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 841543207
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c800cec03cbc03d003c8c0f2c00f73031000f700310000000310c0c4c03d
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccc3f3f0fcf33f300fccf0cefc33830ce3033bc0cecc33b03f3
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 8521551207
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33332cf0c8333233cf4cc3d30cf73032300f40031030c433000000003000fc000c3d
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c03f33033ccccf0c33b33f2cffcb30f2cfcc800f2cf3c83cce
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 21321551207
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33032003c8c03d03cf4cf3d0ff0000310000033c003f000f31
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03f3303fc0fffcffc830ce0cfcb33f20ffc83cce
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 841575207
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcc33dccf40f200c433100000c0330303d
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 841583207
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3ce3f383f2cff40f2333b0fdc0f40fd0fc400000c4cf13fc43fd
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 8521591207
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf3338cf23fc8fcecff733dc3f40310000300c0f40f2
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 21321591207
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f383f33fc80f233c8ccec3f703dccf403100003c00cc73fd
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 2127847327
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c400cc000c40300000030000c30030300
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc00f3303c30ce330c400f20c3c803f3
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 2127847527
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc40031300c40f31c0f0000fc00003000000f000cfc
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00fccc00f33c3c30ce0c3c80cf20f3c83cce
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 3407847207
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00ffcfccc00f0cfcff0ce00fccf3f30c338c0f2f03cb0031000000031003c8f0ce
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 8527855207
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc00d0000c0000c40f2
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 8527863207
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc00d0000c0000c40f2
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 8527871207
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c80332000c80c0d330370032000373300000c730000000030000cc00c00d
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003cc0cf333ccc0f3033cc03f3300cf330e0c33b300e003c8300e0cc3800f3
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 8527879207
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc8c323cc80f23c000310000c000c0000d
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fcf00f3f380330ccf30f
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 8527895207
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc00d0000c0000c40f2
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 8527903207
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc00d0000c0000c40f2
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 8527911207
noncomputable def c2170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32000c4000d0303433000000030000f0003f00
noncomputable def c2170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcb3cf2ccfc800f2cf0cb3332cfccb30f2
noncomputable def c2170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2170tll c2170tlr
noncomputable def c2170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc33333cccc0330f03830ce0f338cc33
noncomputable def c2170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3ccf0f3003ccc0f30c3cc0cf
noncomputable def c2170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2170trl c2170trr
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2170t⟩
theorem c2170tll_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tll.values = true := by
  decide +kernel
theorem c2170tlr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlr.values = true := by
  decide +kernel
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2170tll c2170tlr (by decide +kernel) c2170tll_closed c2170tlr_closed
theorem c2170trl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trl.values = true := by
  decide +kernel
theorem c2170trr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trr.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2170trl c2170trr (by decide +kernel) c2170trl_closed c2170trr_closed
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 8527919207
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3c0cf0fcccce00cf00f3cc800d30c83000000c0000c40f2
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 8527935207
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc03d0000c0000c40f2
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 8527943207
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c0ce33383f330c403d0000c0000c40f2
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 8527951207
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f033c3f303c8ccec03c03d30c83000000c0000c4f32
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 8527975207
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3c0f233383f300c43310000c00030003d
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 8527983207
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcccce3f3b00f03c80f100f4f000000c0000c43f2
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 8527991207
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc03d0000c0000c40f2
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 8527999207
noncomputable def c2178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f40031000f433000000030000f0003f00
noncomputable def c2178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcb3cf2ccfc800f2cf0cb3332cfccb30f2
noncomputable def c2178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2178tll c2178tlr
noncomputable def c2178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc33333cccc0330f03830ce0f338cc33
noncomputable def c2178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3ccf0f3003ccc0f30c3cc0cf
noncomputable def c2178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2178trl c2178trr
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2178t⟩
theorem c2178tll_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tll.values = true := by
  decide +kernel
theorem c2178tlr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tlr.values = true := by
  decide +kernel
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2178tll c2178tlr (by decide +kernel) c2178tll_closed c2178tlr_closed
theorem c2178trl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178trl.values = true := by
  decide +kernel
theorem c2178trr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178trr.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2178trl c2178trr (by decide +kernel) c2178trl_closed c2178trr_closed
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 9807847207
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33383f3003c0f2000003130c40ce
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 14927863207
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2f003400f2303cb0031000033000000c4c00d
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fff3f3300fc33f33c33bf0ce00fccf3f3
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 14927895207
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc00f20c33803f3000c4000d000003000cc000c00d
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 14927903207
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc30ce003c800ce00fcc3031000373000000003000000c4c00d
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 14927935207
noncomputable def c2183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc30ce00fccc03d000033000000c400f2
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2183t⟩
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  decide +kernel
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 14927943207
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf43031cc0c40031000003000cc0030031
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033bc0f20033b00f2300f7c03d003c8c0f2
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2184tll c2184tlr
noncomputable def c2184trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fccf0cef033830cecc33bf0ce
noncomputable def c2184trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300fff3f30cfcf33f33cfcc003f
noncomputable def c2184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2184trl c2184trr
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184trl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trl.values = true := by
  decide +kernel
theorem c2184trr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trr.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2184trl c2184trr (by decide +kernel) c2184trl_closed c2184trr_closed
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 14927975207
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310f3033cc0000c730c00000330000c3000cc0
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f33803f3300fc0cf200cf4c33d003c830ce
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 16207847207
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033830cec033bc0f200338c0cec03cb3031003cb00310000000310c0c4c0f2
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03f000fcf3f3fcfcf003f0cfccc3f3f0fcc03f33c33bf0cec0fcf33f3
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 21327855207
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfc0f233383f300c433100000c0330030d
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 21327863207
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f383f233383f30c340f10fc4fc00000cc000c40f2
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 21327871207
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccce0fcc30d0000cc000c40f2
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 21327879207
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff00fccc03f300cc300e0c33800f3cc0c8030d03c3433c00000030c0000c400f2
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 21327895207
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f33383f3c0fc30d0000cc000c40f2
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 21327903207
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f33383f3c0fc30d0000cc000c40f2
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 21327911207
noncomputable def c2193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032000c4030d03c3433c00000030c00f3003fc0
noncomputable def c2193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcb3cf2ccfc800f2cf0cb3332cfccb30f2
noncomputable def c2193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2193tll c2193tlr
noncomputable def c2193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc33333cccc0330f03830ce0f338cc33
noncomputable def c2193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf3f300fccc3f30cfcc0ff
noncomputable def c2193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2193trl c2193trr
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2193t⟩
theorem c2193tll_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tll.values = true := by
  decide +kernel
theorem c2193tlr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tlr.values = true := by
  decide +kernel
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2193tll c2193tlr (by decide +kernel) c2193tll_closed c2193tlr_closed
theorem c2193trl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trl.values = true := by
  decide +kernel
theorem c2193trr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trr.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2193trl c2193trr (by decide +kernel) c2193trl_closed c2193trr_closed
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 21327919207
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320cc430d30c8fc00000cc00f00031
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfc0ffc3fc3f33338fce00cf03f
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 21327935207
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccce0fcc33d0000cc000c40f2
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 21327943207
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cf13fc433d3f000310000cc00f00331
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03f0f38fce0fcf33f
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 21327951207
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc433d03c8fc00000cc00f00031
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3338fce0fcf33f
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 21327959207
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330323fcf7ff3dfccf4333d3ccf43f3d000c4f3c0fcf00f0c00000030c0fc300033d
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00ffc0fffcfcc03f33cfccc03f3c3cfc0330c3cc30ce3c03bf00efc33bf0f3
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 21327975207
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfc0f233383f300c433100000c0330033d
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 21327983207
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcccce3f3b03f03c80f10cf4fc00000cc000c43f2
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 21327991207
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f33383f3c0fc33d0000cc000c40f2
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 21327999207
noncomputable def c2202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbddc09d32b40971f74cad000026d32940970274cad4ddc09d32b52e580fba70bb9603ee9c12e58013a7000000000400004804da40bb96004e9c00000002281
noncomputable def c2202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137b8274766bdee09d1d9aee58000e4e001226d1d9809b827476600000114e08004804581ebddc7dd32b57c480003825f160000e092e58002e36
noncomputable def c2202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337646861485) c2202tll c2202tlr
noncomputable def c2202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72f8001f6bc004ce99bbb02600009a5dcbe000099f72f8001f69c00008a74830000da6520eee58007e6e4dee7dd1d9af7b9f7476672f8000120dcbe000058b
noncomputable def c2202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137700fb5d3bddc03ed74c097004d5d34ddc004d74ef7700135d3026fba66eed37bee99bbb4def3a66eeef7bce99bbb0013ba66eeef7bee99bbb
noncomputable def c2202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41824132027) c2202trl c2202trr
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41774696294) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x7d9f7404e826d0009804d000e01140010000), (unpackWindows 11 3 5 0xe5f2f7ba6f7026f7bb9377012ebb96972c0048000), c2202t⟩
theorem c2202tll_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tll.values = true := by
  decide +kernel
theorem c2202tlr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tlr.values = true := by
  decide +kernel
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337646861485) c2202tll c2202tlr (by decide +kernel) c2202tll_closed c2202tlr_closed
theorem c2202trl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trl.values = true := by
  decide +kernel
theorem c2202trr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trr.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41824132027) c2202trl c2202trr (by decide +kernel) c2202trl_closed c2202trr_closed
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41774696294) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 22607847207
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f3f383f303fccce03c83f20fc400000c4cf13fc43ce
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 14934247287
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c800310c0cb300c00000000c0c030030c
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc03f3003fcc0330c03830ce000cc00f3
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 2134247487
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03200cf000313c0c8303c00000c03cf00f3303c
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cf00fcc30cfcc33cf0333c03830cecc0cc30f3
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 8534247487
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbf3c00c433c0000c3cf0f0f3c
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c3f3333ccf3f038ccef0cfcf3
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 11094247487
noncomputable def c2207tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000003c30f033c
noncomputable def c2207tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c3bff2fcc80f2f3cbc0e
noncomputable def c2207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2207tll c2207tlr
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fff30fccff3333ccf33ccff3330cfcce3f3bfcef0cfcf3
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207tll_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tll.values = true := by
  decide +kernel
theorem c2207tlr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tlr.values = true := by
  decide +kernel
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2207tll c2207tlr (by decide +kernel) c2207tll_closed c2207tlr_closed
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 14934247487
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33ccccef0cc3f303c8031f0cbc3c0000c3c0cf3c0e
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 21334247487
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff033c0000c3cf0f03fc
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333ffc3303cbc0e3338cf3
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 23894247487
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0effcbc0e03cbc32fccbcf2fcf033c3cf0c3c0000300f0f0031
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffffcc3f33fcccff33cfc33fcccfcef3383ceff3bcf3
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 870247227
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f303c80fe33f803130c4c0c0003000f033c31
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 4710247247
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb0f233cbcf200c70310000c0cf0300f2
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333fbcfe0fcfff3
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 5990247247
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fb0f233cbcf2c0c4c320003c0c00c40f2
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfffcc00f0fcf3f33fcc0cf
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 12390247247
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf20cfc830f20fcc800f23c3cbc031f0fc4ff0c00000f00c000c7cff1
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c03cf03c3c0ccf0cf3c033303ccc3cfe3ffc830fe030cc03f3
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 17510247247
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f333fbcfe0ffc0f233c80310003c0cc0c7cf2
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 18790247247
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233cb0310003c0c00c7c32
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 870255267
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c4c31f0c4c0c0003000f003c0c
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f8cf3f3cc0fec0c80f2f0f8cfe
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 870295267
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c4c0df034c0c0003c000033c0c
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cccfe03c8c3ef0f80f3
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 870303267
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f333f80f2f0f8cf3f03400d3037c0c0003c0000c7032
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 870311267
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320034c0df037c0c0000c00f000031
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303cccf3f3cfc3e03c803e30f8cfe
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 870375267
noncomputable def c2221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcc03c0333cc0033003cc03f30330c03c303f0000000330000c303f0c0
noncomputable def c2221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03df00f400313f333fccc00cc7f0cc0333030cc3cc33f30c3c3303ccc
noncomputable def c2221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2221tll c2221tlr
noncomputable def c2221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf2300fbc0f2f00c800f2033c8333d3ccf4c33dfc0f4033df0cf7f33d
noncomputable def c2221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcff0f3ff3f8f0f300fcc30fefc3f8c33efc0f8033ef0cf83cfe
noncomputable def c2221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2221trl c2221trr
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c2221t⟩
theorem c2221tll_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tll.values = true := by
  decide +kernel
theorem c2221tlr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tlr.values = true := by
  decide +kernel
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2221tll c2221tlr (by decide +kernel) c2221tll_closed c2221tlr_closed
theorem c2221trl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221trl.values = true := by
  decide +kernel
theorem c2221trr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221trr.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2221trl c2221trr (by decide +kernel) c2221trl_closed c2221trr_closed
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 870383267
noncomputable def c2222tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3330cc3c333f0cccc030f00c000033000fc00030cc
noncomputable def c2222tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1fff3000310c3c73fcc3cf33f3cc0ff30ffcc
noncomputable def c2222tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c2222tlll c2222tllr
noncomputable def c2222tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03dfffc4c03df00f73ff1fc3c40ff10ffc4fff1
noncomputable def c2222tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fd30ff7c3fd0cff7f0fd0c3f730fd3c3f403fd
noncomputable def c2222tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2222tlrl c2222tlrr
noncomputable def c2222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2222tll c2222tlr
noncomputable def c2222trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032cfff4fffdffff7cffdfcff40ffd33ff43ffd
noncomputable def c2222trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fefc0f8c0fef03fbc03e003c80ff2300f8f03e
noncomputable def c2222trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2222trll c2222trlr
noncomputable def c2222trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffefcff80ffe33ffb33fe30ffbc3fe0cff8f3fe
noncomputable def c2222trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33c3cff0f300fcc30f3cfff8fffeffffb30f3
noncomputable def c2222trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2222trrl c2222trrr
noncomputable def c2222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2222trl c2222trr
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2222t⟩
theorem c2222tlll_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tlll.values = true := by
  decide +kernel
theorem c2222tllr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tllr.values = true := by
  decide +kernel
theorem c2222tll_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c2222tlll c2222tllr (by decide +kernel) c2222tlll_closed c2222tllr_closed
theorem c2222tlrl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tlrl.values = true := by
  decide +kernel
theorem c2222tlrr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tlrr.values = true := by
  decide +kernel
theorem c2222tlr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2222tlrl c2222tlrr (by decide +kernel) c2222tlrl_closed c2222tlrr_closed
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2222tll c2222tlr (by decide +kernel) c2222tll_closed c2222tlr_closed
theorem c2222trll_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trll.values = true := by
  decide +kernel
theorem c2222trlr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trlr.values = true := by
  decide +kernel
theorem c2222trl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2222trll c2222trlr (by decide +kernel) c2222trll_closed c2222trlr_closed
theorem c2222trrl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trrl.values = true := by
  decide +kernel
theorem c2222trrr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trrr.values = true := by
  decide +kernel
theorem c2222trr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2222trrl c2222trrr (by decide +kernel) c2222trrl_closed c2222trrr_closed
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2222trl c2222trr (by decide +kernel) c2222trl_closed c2222trr_closed
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 870391267
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccf3f3cccfef0f80fef3fb03230f7c3df030000f000c0c00c40f2
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 2150247287
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf233fb0f230c80f233cb0cc00c7c0c000000c0333031
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cff3ffcc3f300cf033cfcc00f
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 5990247287
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f803333cbcf233f8c3203c80310003c0cc0c70f2
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfffcc00f0fcf3f33fcc0cf
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 12390247287
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x137bdef4800008a748300137a4af48004d257bd200132bdef4800000453820012011627800000022810000000040009880027148b960000e093168007bd2
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9880f46bb00127bd251c0005ef7a274c5c001e8bc09880f7a3700017a4a89c0005257a2700012bd120c0005ef44834c5c000162c0004af7a27
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86328451) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f7bcaf7a4ae03dcf7a5e92000e01140010000), (unpackWindows 4 3 5 0x26298b80048000), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86328451) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 14950247287
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff300cfc03300fcf3032003c8f00c00003300c000c430fe
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 18790247287
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc3333f8cf2f3cbcfe03c8c32f0c80310003c0cc0c70f2
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 22630247287
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc0ff0c3f83ffef00ccf3f1cc0c8f3cc00000f00c000c400f2
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 23910247287
noncomputable def c2230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7fcc00c7ccc0003c0c3330fcc
noncomputable def c2230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c2230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2230tll c2230tlr
noncomputable def c2230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0330fccffef3f83fecffbffe
noncomputable def c2230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ffffcf03f03fc3ff
noncomputable def c2230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2230trl c2230trr
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2230t⟩
theorem c2230tll_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tll.values = true := by
  decide +kernel
theorem c2230tlr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tlr.values = true := by
  decide +kernel
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2230tll c2230tlr (by decide +kernel) c2230tll_closed c2230tlr_closed
theorem c2230trl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230trl.values = true := by
  decide +kernel
theorem c2230trr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230trr.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2230trl c2230trr (by decide +kernel) c2230trl_closed c2230trr_closed
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 25190247287
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3f03fc03f3fc3fbc0333cfcf3032003cbf00c00000f00c000c430fe
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 870247327
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233fbc0c000000c3030031
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 870255347
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83f330340f203f803130c4c0c0003000f03000d
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 870295347
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f8031000000cf030c0d
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 870303347
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f800d0003c0c00c4c0d
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 870311347
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f330f80f200f8cfe30340310037c000000c00f030032
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 870375347
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3d03c8cfe03300310003c0cfc30331
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 870383347
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8f3d03f43f20fc7fcc00c7f0c0003c0cf330c3d
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 870391347
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203f8cfe00c403d0000c0cf030c3d
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 870255367
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe33f803e30340f230f8c31f030031f000000c000c00303000d
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 870295367
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303c8c3e33f8031303400c0003c00f030032
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 870303367
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f230f8cfe00c400d0003c00f030c0d
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 870311367
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f330f80f200f8cfe30340310037c000000c00f030032
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 870375367
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7f0c0333cc00003c00fc03c0c
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe03ccc3e3cf433203c8f3e
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 870383367
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e33f8ffe03c83f230f4f3d03f4c3e
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 870391367
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83f330f80f200f80fe00f7c0c00c7c000000c003030c3d
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 2150247387
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03f8cfe0fcc03130c4c0c0003000f0300f2
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 5990247387
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccfe33cbcf2f3f8c3203c80310003c0cc0c70f2
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cc0ff03fff3cfccff3003c0cf
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 8550247387
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303c0cf00cc0f233f83f330cbf0c00c400c0000300f030f32
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 12390247387
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c323cc80f2f333fcc0003c0cfc30031
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3c0cf0ccc3f333f8ffe00cc00f
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 16230247387
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccfe0fcfc310003c0c00c40f2
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 18790247387
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fccc3ff0fc0f233f80310003c0cf0cbc33
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 21350247387
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f333fcc00c7f0c00003c0f0300cc
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fccc3f3cfcffe33c8ff233f8333
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 23910247387
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfe0fcc03f00c40f20000c0cf0300fe
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 25190247387
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20003c0c00c4cfe
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 870255427
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfe03c8c0df0340fe30c7c3c00c7c00000300030f3c31
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 870295427
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0fcfc0d0034c0d03c8c3cf0f3c000000c0000f0031
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 870303427
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0d03c8cfe00c400d0003c00f0f0c0d
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 870311427
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe03ccc3e03c803ef0fbc0d0034c0df0f00003003c0000c4032
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 870375427
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0fcfc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 870383427
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ffbffdf3f43fd3ff40f2
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 870391427
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f303c80fe33f803130f4c3c0003c00f0f3c3d
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 870247447
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbc310003c3c00c40f2
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 2150247467
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03cb3032c00c43032fc0c8f03cfc0f3003c00000003cf00f00031
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33f00cffcfcc00cff033f03f3f0fcff0fe0c3fb30fe00fccf3f3
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 5990247467
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe00cfcf2c3c8cf233f8c32f0c80310003c3cc0c40f2
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fff3cfccff3003f0cf
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 8550247467
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2ffcc800f2fc0c80031030c7fc320fcf0333c03cf0f03c000000f003f0f0ff3c
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf03f3c3fcf3f33c03f33c33c33cf0c3f8fff2fffcbf3f20cfc8f3f20ffc83cfe
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 12390247467
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c32000c43032fc0c8f33c00000f03c3f0f0ff3c
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc83cf2ff3c830f2fcccbff32003cbf0f2
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2267tll c2267tlr
noncomputable def c2267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00ccc0f3300fcc3cfe0ffcbfff20c3f80033
noncomputable def c2267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf03f3cfccf0fc3c00cf3c33c03cf
noncomputable def c2267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c2267trl c2267trr
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267trl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trl.values = true := by
  decide +kernel
theorem c2267trr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trr.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c2267trl c2267trr (by decide +kernel) c2267trl_closed c2267trr_closed
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 14950247467
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33f83f333ffc320003c3c00c40f2
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 18790247467
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc330fcfc3ff0c80f20003c3c00c4cfe
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 21350247467
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfe03c8cfe0fcfffc00c43fc0003c3c3ff3c32
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 25190247467
noncomputable def c2271tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x379db6adcd400000008a0409d816dcd4de7605b735009db6adcd4de7600022b009d80edcd4000000004000998002794de76000227379d80edcd4
noncomputable def c2271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ef2b6d76db3bc800bdb64ef276d76db3bc9db5db64ef2001f6db3bc8007db600000114e09337800058a001201166793bc800bdb6
noncomputable def c2271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3554219656066) c2271tll c2271tlr
noncomputable def c2271trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x266002dafc00036b74830000b6d6e9c00055b5ba70012b6d7778004d5b5dde4ef356d76db3bcd5b5db6001276d777800008a7483
noncomputable def c2271trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcef2dab6bbf3bc80edaef0012dab6bbd3bcb6adaef027756d5b9f79dd5b56e7001205b6b3c09d9db56e7de7676d5b9d3bc80edaef
noncomputable def c2271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821849835207) c2271trl c2271trr
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555341327798) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156d56da9db56d5a05b4076800b000e01140010000), (unpackWindows 7 3 5 0x1bcec09de7794ef204cc0048000), c2271t⟩
theorem c2271tll_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tll.values = true := by
  decide +kernel
theorem c2271tlr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tlr.values = true := by
  decide +kernel
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3554219656066) c2271tll c2271tlr (by decide +kernel) c2271tll_closed c2271tlr_closed
theorem c2271trl_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271trl.values = true := by
  decide +kernel
theorem c2271trr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271trr.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821849835207) c2271trl c2271trr (by decide +kernel) c2271trl_closed c2271trr_closed
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555341327798) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 2150247487
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cbc3230c7c3103c803103f30fc30f0000c00303cf0f3031
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccf303cccf0f3cff30fcf3f330cf0fe33fbcfef0cfff3
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 5990247487
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc3333f8cf2f3cbcfe03c8c32f0c80310003c3cc0c70f2
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fff3cfccff3003f0cf
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 12390247487
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4def7bd20000229d20c004d192bd20012c95ef48004caf7bd28bd60000e08000004538200000000400098800279400000008a04004804589e
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x127a3251c0005ef7a274c5e001e8bc09880f463f0001464a89c0003257a2700012bd120c0005ef44834c5e000162c0004af7a27
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52774019) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f7bcaf764ae03d28c91e8c000e01140010000), (unpackWindows 4 3 5 0x26298bc0048000), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52774019) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 14950247487
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc330fcccfff0c80f20003c3c00c4cfe
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 18790247487
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc330fcfc3ff0c80f20003c3c00c4cfe
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 21350247487
noncomputable def c2277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3303c8cfe0fcfffc00c43fc0003c3c3ff3c32
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2277t⟩
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  decide +kernel
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 23910247487
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3203cbcfc0003c3c33f0031
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff83f3
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 25190247487
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3203cbffc0003c3cf3f0031
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 870247527
noncomputable def c2280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe0cc7ffc00c40f20ff0cfcf3f3c3c00003c0fcf0ffc
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2280t⟩
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  decide +kernel
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
