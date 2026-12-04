import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3325M : Machine 4 := unpackMachine4 9999989217
noncomputable def c3325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cbcf2f0c833d0ff7f3203c4c313cc43f000c0cf03fc03f1
noncomputable def c3325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333f3cfcc3f3f3c03f0cfc3cf033cccccce3038f0e3f383f3
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3325t⟩
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tl.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tr.values = true := by
  decide +kernel
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 11279989217
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38f3230c83320fc80f10fc43f000c0cf03fc03fd
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03f30f033f0f30fcf3333f3b03303cf3f3
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 16399989217
noncomputable def c3327tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e5e5400000032810000748ca06bea8000281000000006000003ce9180000a00272c3dea8000281
noncomputable def c3327tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf3a5838000272f382000a000183bdea80095e52b3a9cbee77dea8000da567aa04e66f7d528000382
noncomputable def c3327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4215644621725) c3327tll c3327tlr
noncomputable def c3327trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x158000120fdef001bf56015997dfdd8acf2733f56f7aa005fd199ef012bf56f7bc04afd599ef001bf56
noncomputable def c3327trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7bc0002bbfd5f0000adf2b3c9cbeb7fdef0009aafafaa001e25fdea80078970159979fa9d9ef0139acf
noncomputable def c3327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106853507) c3327trl c3327trr
noncomputable def c3327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3017885712198) c3327tl c3327tr
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9ca72f79d200272f38000), (unpackWindows 9 3 5 0x7bde67bdeaf8acf7bd5afaa02b00028000), c3327t⟩
theorem c3327tll_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327tll.values = true := by
  decide +kernel
theorem c3327tlr_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327tlr.values = true := by
  decide +kernel
theorem c3327tl_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4215644621725) c3327tll c3327tlr (by decide +kernel) c3327tll_closed c3327tlr_closed
theorem c3327trl_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327trl.values = true := by
  decide +kernel
theorem c3327trr_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327trr.values = true := by
  decide +kernel
theorem c3327tr_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106853507) c3327trl c3327trr (by decide +kernel) c3327trl_closed c3327trr_closed
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3017885712198) c3327tl c3327tr (by decide +kernel) c3327tl_closed c3327tr_closed
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 17679989217
noncomputable def c3328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff20c0380ff230ff730320ffc800f103fc730f0000c030f003fc003fd
noncomputable def c3328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff300fcc0ff30fff3fce300cf33cecc33833ce0ff380ff3
noncomputable def c3328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c3328tl c3328tr
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3328t⟩
theorem c3328tl_closed : every (GhostNGram.checkLocal c3328M c3328S 2) c3328tl.values = true := by
  decide +kernel
theorem c3328tr_closed : every (GhostNGram.checkLocal c3328M c3328S 2) c3328tr.values = true := by
  decide +kernel
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 2) c3328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c3328tl c3328tr (by decide +kernel) c3328tl_closed c3328tr_closed
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 21519989217
noncomputable def c3329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3ff0333338fce0fcc3f20fc43fd3fc003033c03f003c4c0e
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3329t⟩
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  decide +kernel
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 22799989217
noncomputable def c3330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff43f20ff4ff1ffc4ffdf3c40f133c7cf000c0cf00fc03f1
noncomputable def c3330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff0fcf03fc3fcfceff3bccef038cce0f3b033
noncomputable def c3330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3330tl c3330tr
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3330t⟩
theorem c3330tl_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tl.values = true := by
  decide +kernel
theorem c3330tr_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tr.values = true := by
  decide +kernel
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3330tl c3330tr (by decide +kernel) c3330tl_closed c3330tr_closed
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 24079989217
noncomputable def c3331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20ff4cf20fc80f100c0cf00fc03f1
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fcec0cf03f
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3331t⟩
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 2316957277
noncomputable def c3332tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x41c5800072190529e6536cd5084a7994db3540529e0076544c84a84000764a107166536d03c84a7801d95130f2a10001d92800014000764a052a10001d9280000194c70c000000000003003ca7800000c01429e000003000000194db405142a10001d928
noncomputable def c3332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2a12801d94e1563ca007653857942801d94e14a84a4db3617979428000385e4014a4db361790052801d94e15071600764f210000131c314040000007653152a12994db4210014a6536d08458f2994db4211e50a6536d084000000003140563ca0000e179
noncomputable def c3332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498662883055984) c3332tll c3332tlr
noncomputable def c3332trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2a12800001c0dc5901d94dc6e0052800001c0d42901d94dc6e14a40765371b8f2901d94dc6e84a40765371b8a7940001ca6684a8594db28d9c58f0001ca667162000007078f2a100000a0e50a840000283800056531ca0e14a8594db28d800101d94dc6e
noncomputable def c3332trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa84a1d94de6f2907001d9593d641c0076564f84a8476536cacf2a11d94db2b50a8476536cac041c0076564f29e5076536cac00051d94db2b7163c76536cade50a00001e1f0000076531c0d63ca00001e1f005287653787c52a11d94db2b
noncomputable def c3332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 389347375318787) c3332trl c3332trr
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839054) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x6536c01d91d94d94c70001c0000), (unpackWindows 25 3 6 0x212a150a84f2a114a86129e14a79641c29070041c41c58a79471642129050a40f29014a4000107163ca84a7942963ca00529c588000140000), c3332t⟩
theorem c3332tll_closed : every (GhostNGram.checkLocal c3332M c3332S 2) c3332tll.values = true := by
  decide +kernel
theorem c3332tlr_closed : every (GhostNGram.checkLocal c3332M c3332S 2) c3332tlr.values = true := by
  decide +kernel
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 2) c3332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498662883055984) c3332tll c3332tlr (by decide +kernel) c3332tll_closed c3332tlr_closed
theorem c3332trl_closed : every (GhostNGram.checkLocal c3332M c3332S 2) c3332trl.values = true := by
  decide +kernel
theorem c3332trr_closed : every (GhostNGram.checkLocal c3332M c3332S 2) c3332trr.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 2) c3332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 389347375318787) c3332trl c3332trr (by decide +kernel) c3332trl_closed c3332trr_closed
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 2) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839054) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 2316957477
noncomputable def c3333tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x25a5173e1257096940001c95c35a5000072570529c5d164d4c14a7001d74d10529c3e15d3444ca7174593531329c0075d33c0001573e15ca0a7135cf857280001400075ca00000000003004ca7000000c0000005d11c3004ca7c00075ca1329c3e15d33c
noncomputable def c3333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1329c3e15cf4d4ca70f8573cd4529c3e15cf4d35a50f8573c94d6940075cf2525a50f8573c94529c3e15cf3500000f857445400004470c5010000001d74454a70d5cf857686942400075da1a5095cf85768000000003140496940075cf25
noncomputable def c3333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235932703279452) c3333tll c3333tlr
noncomputable def c3333trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x215d11c0d425a000007030000075d11c0c014a000007036942475cf6a19a5098573da8629f2800001c0ca70d1d745a6629c4c00072978a7135cf84a5e0001574472839c4ca0075d17d0001400002839329f00000a0e6942400006878a70d85745a66
noncomputable def c3333trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1c4ca8573dc877132a15cf85cdc4ca1d73dc8770d6a15cf854dc35a1d73e1535096a15cf854c014a8573e17370d68f857511d425a3e15d43f70d6801d7511ca7131d74592b0052875d1707c014a85745c1f5096801d750fd425a1d73e153
noncomputable def c3333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497846839155743) c3333trl c3333trr
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497846839205745) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x5cf84f8570075e15d11d74615cf1d73d74470001c0000), (unpackWindows 14 3 6 0x4ca7d329c14a71c35a50968d69425a50a71329c35c4ca00529a509000140000), c3333t⟩
theorem c3333tll_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333tll.values = true := by
  decide +kernel
theorem c3333tlr_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333tlr.values = true := by
  decide +kernel
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235932703279452) c3333tll c3333tlr (by decide +kernel) c3333tll_closed c3333tlr_closed
theorem c3333trl_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333trl.values = true := by
  decide +kernel
theorem c3333trr_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333trr.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497846839155743) c3333trl c3333trr (by decide +kernel) c3333trl_closed c3333trr_closed
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497846839205745) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 3596957217
noncomputable def c3334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff40ffdc00f700fd00ff43ff0003c433f0000c030f003fc00ff1
noncomputable def c3334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c0ff333fccc0cf300ccc0f30c03833ce0ff38c3f3
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3334t⟩
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tl.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tr.values = true := by
  decide +kernel
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 4877117217
noncomputable def c3335tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x564a9573db85e0a7903000002577000014a9573db85e1929e4255cf6e13040c7232573e55ca0529e4255cf6e1308ca7909573db84c1031c4895cf9572848a7950000095ca2329e540000257280000002573c90c0000000000000030048a7860000000c02329e180000003000000050000095ca0a7908c95cf95728
noncomputable def c3335tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1573db8592942329e0000035465c8ca7800000d5190000000002573c5400000000000c5010000005cf2431405c48a7800000d5197908ca9573db85e108d92a55cf6e17872364a9573db85e236592a55cf6e17865964a9573db85e1e6592a55cf6e17829e64a9573db85e0c7232a55cf6e178
noncomputable def c3335tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 388878181764358520) c3335tlll c3335tllr
noncomputable def c3335tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1031c8d73db8592931c8d95cf6e164a4a7908d73db859298ca7995cf6e164a4529e6573db8592964a7995cf6e164a5e4236573db859294236595cf6e164a636596573db8592929e6595cf6e164a596596573db859290056595cf6e164a456596573db859297996595cf6e164a5c8d96573db85929
noncomputable def c3335tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1929e4173e55cf8d72329e0002573d54529e4173e55cf8d71229e0002573d55c8ca7973db8594179031c5cf9578d2508ca7800095cf558d929e5cf6e16505964a7973db8594179929e5cf6e16504014a7973db8594164a7900002578cc6329e4000095e33115929e5cf6e1650508ca7973db85941
noncomputable def c3335tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 372079132895732529) c3335tlrl c3335tlrr
noncomputable def c3335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 94932697635113) c3335tll c3335tlr
noncomputable def c3335trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1031c48000024a5e79929e5cf95740fa364a7973e55d03e15929e5cf95740f8014a7800095d03e72329e00025740f9964a7973e55d03e0000052573c92839229e54000000a0e8ca795000000283908ca7800000060279031c5cf9573e35c48a780000006020000050000002838a79030000001c26
noncomputable def c3335trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xc7236655cf6ca868ca7999573db2a19e4236655cf6ca8614a7999573db2a1908d96655cf6ca867236599573db2a19929e6655cf6ca868d96599573db2a1996596655cf6ca867996599573db2a1801596655cf6ca8640c7232573e5297800056655cf6ca861596599573db2a18a7996655cf6ca86
noncomputable def c3335trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 754644033288161886) c3335trll c3335trlr
noncomputable def c3335trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1c8ca78f9573db438d929e3e55cf6d0d08ca78f9573db4365929e3e55cf6d0c014a78f9573db4315929e3e55cf6d0de64a78f9573db4300014a0095cf789cc71228000001e277908ca000000789de40c7000000090300014a000000240ca795280000009030000000095cf240de40c7000095d23f
noncomputable def c3335trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xc7232802573de977908ca0095cf95ecc7232802573e57b29e40c3e55cf6dcd08d928f9573de6f72364a3e55cf79bcc7122802573e57b8d964a3e55cf79bd965928f9573de6f79964a3e55cf79bc015928f9573de6f8ca790000009317d929e4095cf94c5f15964a3e55cf79bca79928f9573de6f
noncomputable def c3335trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 372079132886060127) c3335trrl c3335trrr
noncomputable def c3335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 754637711724502166) c3335trl c3335trr
noncomputable def c3335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2533807053853806477) c3335tl c3335tr
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x2573e59573db5cf9570002573e55cf0095cf2573c9000009000000), (unpackWindows 46 4 6 0x40c72329e42372329e42329e8d929e79929e65929e15929e71229e00529e79031c31c8d97908d98ca79964a79914a79972365942365929e6598d96597996596596591596590056590001598ca79548a79540c7128ca79064a79014a79029e40c31c8ca7908ca72364a42364a29e64a8d964a79964a65964a15964a00564a31c48a00014a000005000000), c3335t⟩
theorem c3335tlll_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tlll.values = true := by
  decide +kernel
theorem c3335tllr_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tllr.values = true := by
  decide +kernel
theorem c3335tll_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 388878181764358520) c3335tlll c3335tllr (by decide +kernel) c3335tlll_closed c3335tllr_closed
theorem c3335tlrl_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tlrl.values = true := by
  decide +kernel
theorem c3335tlrr_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tlrr.values = true := by
  decide +kernel
theorem c3335tlr_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 372079132895732529) c3335tlrl c3335tlrr (by decide +kernel) c3335tlrl_closed c3335tlrr_closed
theorem c3335tl_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 94932697635113) c3335tll c3335tlr (by decide +kernel) c3335tll_closed c3335tlr_closed
theorem c3335trll_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335trll.values = true := by
  decide +kernel
theorem c3335trlr_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335trlr.values = true := by
  decide +kernel
theorem c3335trl_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 754644033288161886) c3335trll c3335trlr (by decide +kernel) c3335trll_closed c3335trlr_closed
theorem c3335trrl_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335trrl.values = true := by
  decide +kernel
theorem c3335trrr_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335trrr.values = true := by
  decide +kernel
theorem c3335trr_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 372079132886060127) c3335trrl c3335trrr (by decide +kernel) c3335trrl_closed c3335trrr_closed
theorem c3335tr_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 754637711724502166) c3335trl c3335trr (by decide +kernel) c3335trl_closed c3335trr_closed
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 3) c3335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2533807053853806477) c3335tl c3335tr (by decide +kernel) c3335tl_closed c3335tr_closed
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 4877277217
noncomputable def c3336tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x298a0000c0ac6280003020000f48ca04000013379555a004cf2c4c530000281558c0000a0400280099a8000000006000004de9180b41800267400000003281
noncomputable def c3336tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55266fb2755a0002593e0ca0000483000099bd20e1950000b272aac04ce0fad0c800954e000a0001438002cde950eb41800028980550000483
noncomputable def c3336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481876300546) c3336tl c3336tr
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1334cdf37a40048000), (unpackWindows 13 3 5 0x5a19caac55595685a0c865402a956318a6b18a53140028000), c3336t⟩
theorem c3336tl_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336tl.values = true := by
  decide +kernel
theorem c3336tr_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336tr.values = true := by
  decide +kernel
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481876300546) c3336tl c3336tr (by decide +kernel) c3336tl_closed c3336tr_closed
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 4877437217
noncomputable def c3337tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c630000302558c0000c08000013379555a004cf2c4c630000302b41800267400000003281000000006000004de9180000a00266a00003d23281
noncomputable def c3337tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55266fb2755a0002593e0ca0000483000099bd20e1950000b272aac04ce0fad0c800954e000a0001438002cde950eb41800028980550000483
noncomputable def c3337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481876300546) c3337tl c3337tr
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1334cdf37a40048000), (unpackWindows 12 3 5 0xb4339558aab2ad0b4190ca80552ac6b18c63180028000), c3337t⟩
theorem c3337tl_closed : every (GhostNGram.checkLocal c3337M c3337S 2) c3337tl.values = true := by
  decide +kernel
theorem c3337tr_closed : every (GhostNGram.checkLocal c3337M c3337S 2) c3337tr.values = true := by
  decide +kernel
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 2) c3337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481876300546) c3337tl c3337tr (by decide +kernel) c3337tl_closed c3337tr_closed
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 4877597217
noncomputable def c3338tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x86d404cf7876ac0000302015404cf7840000135795562004d76c55b50133de10000000ca040028009aa8c4180026b60aac00099980000000060000055e9180dab000266600003d23281
noncomputable def c3338tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1549abf09d588000965756d4000309e0cb000048300009abd20e1b50000c27560c000120f6ad800954ec4360025558aac013583e000b57a543b1060000b262ab600255380550000483
noncomputable def c3338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3338tl c3338tr
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5f57a40048000), (unpackWindows 12 3 5 0xc437b56caaded582ab0ac43106436a56d402a80028000), c3338t⟩
theorem c3338tl_closed : every (GhostNGram.checkLocal c3338M c3338S 2) c3338tl.values = true := by
  decide +kernel
theorem c3338tr_closed : every (GhostNGram.checkLocal c3338M c3338S 2) c3338tr.values = true := by
  decide +kernel
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 2) c3338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3338tl c3338tr (by decide +kernel) c3338tl_closed c3338tr_closed
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 4877917217
noncomputable def c3339tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x3c90c5017123000095da1284a00019f7000000000314052859000557280000000000c0000005cf243000001400095ca1048c00025768
noncomputable def c3339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1400002839c4a10155cf6584a7000001808a7120095e13141284019f64a5c4a10067d92949048025784c504a10155cf65
noncomputable def c3339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9817877) c3339tll c3339tlr
noncomputable def c3339trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14a000009034128400092979c4a100024a5e4a164000629f9c4900155d23e7123000006898529c0095d23e41240055748f9048c00001a56
noncomputable def c3339trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29c4955cf421d241200054c5f4904955cf421c014a2573dc270000095cf240e164a0000151b4a1280000709ca71200024c5f
noncomputable def c3339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320069552834819) c3339trl c3339trr
noncomputable def c3339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23034219022) c3339tl c3339tr
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x155c02570005495cf5cf240009000180000), (unpackWindows 14 3 6 0x7128504a114a71285929c49241271241049071231048c4a128014a000140000), c3339t⟩
theorem c3339tll_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tll.values = true := by
  decide +kernel
theorem c3339tlr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tlr.values = true := by
  decide +kernel
theorem c3339tl_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9817877) c3339tll c3339tlr (by decide +kernel) c3339tll_closed c3339tlr_closed
theorem c3339trl_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339trl.values = true := by
  decide +kernel
theorem c3339trr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339trr.values = true := by
  decide +kernel
theorem c3339tr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320069552834819) c3339trl c3339trr (by decide +kernel) c3339trl_closed c3339trr_closed
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23034219022) c3339tl c3339tr (by decide +kernel) c3339tl_closed c3339tr_closed
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
