import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c787M : Machine 4 := unpackMachine4 2988853537
noncomputable def c787tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b23294aa900028006aa44b22034aa912c89a52aa400000355e500002b36794000000006000001aaf18000019b3c6000003f36794
noncomputable def c787tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914e6cfcb001532abf2c1914caafcb001539b3f2c0054ca4acb06452032b2c00549a4acb06452692b2c1914ca4acb0
noncomputable def c787tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683626672) c787tlll c787tllr
noncomputable def c787tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55e32812a58fcd9f122963f367c40000000ca04a962b367c48a586955f10a964a557c48a592955f122962b367c4
noncomputable def c787tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9600065554b2357e6c94002d9f9b254b2367e6c952c8c959b25000a6566c952c89959b25000b2566c94002d5f9b25
noncomputable def c787tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94253697) c787tlrl c787tlrr
noncomputable def c787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727487698884) c787tll c787tlr
noncomputable def c787trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9649598d98a592949554a9619598d98a5865663662961a525552a58034955629600d25552a586949554a964a52555
noncomputable def c787trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12c880ca4e6000a6abd238002caaf48e000b9b3d23a29659f98d92a5957e636629655f98d92a5967e6364002800048e
noncomputable def c787trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376804440281) c787trll c787trlr
noncomputable def c787trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914ca5292b6452001a4ad91480d292b6452694a4ad2c8e6cf4e64b2329293992c89aaf4e64b232abd3980548000303
noncomputable def c787trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914bf3663f0152acd98fd914ab3663f0152fcd98fc054ca5563f645203558fc0549a5563f645269558fd914ca5563f
noncomputable def c787trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683670079) c787trrl c787trrr
noncomputable def c787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290799457510) c787trl c787trr
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376727553365) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xb3f357e64ac99597e6cacda52a9a5501ab2948d2900d2cd9f2abcd57ca4a349403280030000), (unpackWindows 7 3 5 0x9646296152c645202a40028000), c787t⟩
theorem c787tlll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlll.values = true := by
  decide +kernel
theorem c787tllr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tllr.values = true := by
  decide +kernel
theorem c787tll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683626672) c787tlll c787tllr (by decide +kernel) c787tlll_closed c787tllr_closed
theorem c787tlrl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlrl.values = true := by
  decide +kernel
theorem c787tlrr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlrr.values = true := by
  decide +kernel
theorem c787tlr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94253697) c787tlrl c787tlrr (by decide +kernel) c787tlrl_closed c787tlrr_closed
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727487698884) c787tll c787tlr (by decide +kernel) c787tll_closed c787tlr_closed
theorem c787trll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trll.values = true := by
  decide +kernel
theorem c787trlr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trlr.values = true := by
  decide +kernel
theorem c787trl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376804440281) c787trll c787trlr (by decide +kernel) c787trll_closed c787trlr_closed
theorem c787trrl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trrl.values = true := by
  decide +kernel
theorem c787trrr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trrr.values = true := by
  decide +kernel
theorem c787trr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683670079) c787trrl c787trrr (by decide +kernel) c787trrl_closed c787trrr_closed
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290799457510) c787trl c787trr (by decide +kernel) c787trl_closed c787trr_closed
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376727553365) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 2988877537
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033c33fc00d0c0f833fe003f000f1000c003f00c0f00ff1
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 2988893537
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ff0f3fc03ff3c3fcf03f330fcccff3303c3ffc0303c3cfc00030cc0c003f003fc000fc
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf0cf3cf3c3ffe0c0f833fe3c00fcffdf03f7c3fd03fc73ffc3fff000f1f00f43ffd
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 2988917537
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cfcc00cf0030c0fbc03d0cff433fe003c4303c003f003f0000c0f0f0f00f00ff1
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 2988933537
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7c03d003f00ffc003c40ff03ffc003f0000c0f0f03cfc0303c
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c00cf0cf0fff4303ef0ff433fdf3ff433fe
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 2988941537
noncomputable def c792tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb49be69000280069a4000af9be69000000d3794000000006000001a6f1800000f9bc6000004df3794
noncomputable def c792tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8de337cdf70054cdf37dc4de337cdf70a9b80149c4bc6ef9be710a9bd26f9c4bc6f49be712f1b80149c4
noncomputable def c792tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729001949636) c792tlll c792tllr
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a5869bd734a9600065cdbc580019735378828bbb18de337aeec4054828bbb18de20a2eec4054cdebbb14de2032eec637880cbbb10001378ca0537882937dc8de20a4df7000000032810152032eec5378cdebbb1
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685497308) c792tll c792tlr
noncomputable def c792trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa69bd23af1600145cd000a000123af16526f5cd2a58f9bd736f163e6f5cd2a5949bd734a9600145cd
noncomputable def c792trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6f49be2b8a9bbe6f8aebc6ef9be2b8a9b9a6f8ae000b49bd238a9b80068aebc6e001a2baf1b9a6f8ae
noncomputable def c792trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736556174) c792trll c792trlr
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8de2000294e378829363f4de2000294c054829363f4de337cd8fe378cdf363f4de20a4d8fe37880d363f0152034d8fd37880d363f4de2000286ca9b80148aebc6e00522b805480003038de2000286c054cdf363f
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237283821742) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235748705741) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x14052737cc069d26f7cde69bc0030000), (unpackWindows 7 3 5 0x178dca9bc6f14de202a40028000), c792t⟩
theorem c792tlll_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tlll.values = true := by
  decide +kernel
theorem c792tllr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tllr.values = true := by
  decide +kernel
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729001949636) c792tlll c792tllr (by decide +kernel) c792tlll_closed c792tllr_closed
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685497308) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trll_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trll.values = true := by
  decide +kernel
theorem c792trlr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trlr.values = true := by
  decide +kernel
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736556174) c792trll c792trlr (by decide +kernel) c792trll_closed c792trlr_closed
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237283821742) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235748705741) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 2988957537
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc40cfc003c4333c000c003f00c0f000fc
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cfcc33c33cf003f0cf4303e0cff8f0c3
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 4268893537
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ae6d533db8015754cf6e16e6d533db85b9b34cf6e1cd70018ab4015734cf6e1ae6cd33db8000a001aab00005533894000003562500001ab1180000000006000002671180000134ce250ab70018ab4
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b83154ec5baf54cd3b1aebd5334ec6baf34cd3b005bcd334ec5baf34cd3b005bd5334ec2add8aa6771cd726699dc000b8aa6770002a6699dc5b9a0c576e1ae68315db82adc99a6771cd762a99dc
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22954466744) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cd726696ce000a6ac5638ab726696ce000a0001638ab762bbbb5735d8aeeed4002a67158e2adc99eeed4002a67bbad000b8aeeeb40004e232816bae0c553b000000032810001588ca05cd7267bbb5
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ae68000c63015754cdd1c05580d57476b9a0c55c9dae6d5337275b9a0c55c9c055cd337476b9b34cdc9d6e68000c1b5b9b34cdc9dcd700186d6735d8aa5b38ab700066d601560000c0d6e6d533727
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736421910222) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1575048271084) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x6018a80d5aa6734ccd58a671c55299a40030000), (unpackWindows 7 3 5 0xe6b8ab735cd5b9a02ac0028000), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22954466744) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736421910222) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1575048271084) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 4268917537
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cfcc00cf0030c0f833fdf00f833fe003c4303c003f003f0000c0f0f0f00f00ff1
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 4268933537
noncomputable def c796tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a9df77da84ba77ddf6a26a9d777da89aa60c576a12e98315da84ba75ddf6a0000577789400017dde2500006ef1180000000006000001ab1180000003562500028006aa4
noncomputable def c796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3562bbbcd2a5d8aeef34002eefbba50001788ca04002e2bbba554d58aeef34054df77db80000000ca040548315db874d40062ad0a970018ab401535ddf6e00005623281
noncomputable def c796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336191668) c796tll c796tlr
noncomputable def c796trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15356efb9de74d5bbee779d3562bb9de74d40061b5953562bb9de2a5d8aee778002eef148e2a5c0019b58002800048e74d5bbeef34a976efbbcd000a6ac523953500186d6
noncomputable def c796trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aa77ddd5bd2e9df7756f4ba60c555be6a9d77756f4ba75ddd5bc054df777479a9a000318c05480d574701520000c0d2e68000c1b01535dddd1e6a9831556f
noncomputable def c796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727844895198) c796trl c796trr
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457452465101) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bbef15d8018beef5ddc18a80d5dde26ac40030000), (unpackWindows 8 3 5 0x4ba7354ca973a6a54d402a40028000), c796t⟩
theorem c796tll_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tll.values = true := by
  decide +kernel
theorem c796tlr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tlr.values = true := by
  decide +kernel
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336191668) c796tll c796tlr (by decide +kernel) c796tll_closed c796tlr_closed
theorem c796trl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trl.values = true := by
  decide +kernel
theorem c796trr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trr.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727844895198) c796trl c796trr (by decide +kernel) c796trl_closed c796trr_closed
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457452465101) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 4268957537
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12ae757ea89554006aed00028006ba4000bdceae9012a8357ea80001dcf860000000d7894000000006000001af11800001abc46000006757894
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000123800067c3281000babf72940096afdcd501539d5fae000000032819555dceaed0a97773abb401520d5fae00005e23281
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727728630708) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5fb99174b9a000346ca97773a6de0025abf6b98054800030395540069b78a97001a6de000babc5238002f73e48e2a5c0019b7a555773a6de
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1537ee75ed2e6dfb9d6b04aa0d5d5dc12ae757577aa9a00035ad2e68000d6b01520d5dd1c054e75774700017ee7d2eaa6dfb9d6b
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683678535) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699339918) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xee7dabf7b9d001abf739d5c1ab80d7d5e26bc40030000), (unpackWindows 7 3 5 0x954009152e955402a40028000), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727728630708) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683678535) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699339918) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 5548805537
noncomputable def c798tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x148a165d500058593c90940031d50250859754000193cb140000000c00000f2c30000018f2c50014018f24
noncomputable def c798tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x96c07a15c25b859857146e16615c5db859857146c04a15c52201e7541788079d5025b012857176c04a15c
noncomputable def c798tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101100969296) c798tlll c798tllr
noncomputable def c798tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b5d98596c14966165b105198596c89466165b225128596c5db01e857052528596c4144a165b1b5d28596c
noncomputable def c798tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x41465d6e24524c75b4114965d6d0400000c5014147a165b2251e8596c6d77a165b0000b0c501
noncomputable def c798tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22110820716) c798tlrl c798tlrr
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 87711785308) c798tll c798tlr
noncomputable def c798trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x146e1657760053cb243896c03177625b8595dd9b5de75b896d765d6e25051e75b8989479d6e2401400090e
noncomputable def c798trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x25000650fc52593d02f6d700048cd050000c1b51b01e5dd976c079776149000180c52463d02f
noncomputable def c798trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 100631205750) c798trll c798trlr
noncomputable def c798trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2251e86267894661899db5d9862674147a1899db5d286267894000792d0512862678944a1899d051986267
noncomputable def c798trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x5e201e521d78a16548752201e521d78804948789400079edb5c001e7b522012521d48a165487
noncomputable def c798trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 117539627623) c798trrl c798trrr
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39763465279) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 147397761929) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x7a16614a101e85901264f18f00c3cb006000), (unpackWindows 12 2 6 0x5e25225db51b25b6d7894414250149005000), c798t⟩
theorem c798tlll_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlll.values = true := by
  decide +kernel
theorem c798tllr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tllr.values = true := by
  decide +kernel
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101100969296) c798tlll c798tllr (by decide +kernel) c798tlll_closed c798tllr_closed
theorem c798tlrl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlrl.values = true := by
  decide +kernel
theorem c798tlrr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlrr.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22110820716) c798tlrl c798tlrr (by decide +kernel) c798tlrl_closed c798tlrr_closed
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 87711785308) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trll_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trll.values = true := by
  decide +kernel
theorem c798trlr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trlr.values = true := by
  decide +kernel
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 100631205750) c798trll c798trlr (by decide +kernel) c798trll_closed c798trlr_closed
theorem c798trrl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trrl.values = true := by
  decide +kernel
theorem c798trrr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trrr.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 117539627623) c798trrl c798trrr (by decide +kernel) c798trrl_closed c798trrr_closed
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39763465279) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 147397761929) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 8108805537
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03c43f130f8f3c00c03f030f00fc
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc33ffbc03fc0ffc3
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 9388869537
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8c0d03c43f13c34c3c3cf03f000c00f000f00fc
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfff0fc0ffc3cf03fc0cc0333f8ffef00fcc3
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 9388901537
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16b17c5f90b5cda6f8d4cd7369be35335cbe2f8d4000af8be350b5cbe2f8d4000b69be350b5c80169ac0000034de5000280069a4000117c5e5000000001800000f8bc6000001a6f180000137c5e5335c80169ac
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcd7369b2ab735c9a6caad2d7369b2ab735cbe2caad000b69b2a94b5cbe2caad2d7269b2ab4002be2caa50001178ca040004de3281ae6a0b4df9005acdf17e4ae6b37c5f9005a82d37e40000000ca040029a6caa5
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996484118500) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d7369bd718b5c9a6f5c6cd7269bd718b5cbe2f5c6000a69bd238002da6f48ecd72f8bd718002800048e016a0b4f2c6b9a82d3cb1016a034f2c6b9ac5f1cb1016b37c72c6b9acdf1cb1ae6a034f2c4002be2f48e
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b958000b5b01520b4d8feb9582d363f0152034d8fc054cdf163fae5737c58feb9580d363f015317c58fc0548000303ae560002c6cb5c80165ce2d72001973b35c80065cecd72005973ab95c5f163f
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529618421190) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24366750897) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d301a737c62f8da6f34def8bc0030000), (unpackWindows 6 3 5 0x335c96b9ae6a02d40028000), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996484118500) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529618421190) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24366750897) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 10668805537
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03c43f130f8f3c00c03f030f00fc
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc33ffbc03fc0ffc3
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 11948805537
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff83f130f8f3e3cf00fc00c03f030f00f1
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fff0c00ff00ff03f30cc0f
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 14508805537
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffcfc3f033fc3cff3f03c003f00ff0000c003f00c0f0f0fc
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0ff03fc4303e3fff3fffc003c433fe
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 15788813537
noncomputable def c805tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f0303c3ffc00ff00ffc3fff03cfc003f00cfc0f0f0000c3c030fc3c3f3f0
noncomputable def c805tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fcfcff3c3fc00ff0c3fc0cff030fc3c3f0c0fcfc0f000fcf03f3f0fc
noncomputable def c805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c805tll c805tlr
noncomputable def c805trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd3cf37f00dfc3c40ff1fc337fffc003c43ffc33ff3cffc3fff0f0f1
noncomputable def c805trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffff0030fff8f0033c3fc303efc0f8ffcd03f343fcdfff3433fe
noncomputable def c805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c805trl c805trr
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c805t⟩
theorem c805tll_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tll.values = true := by
  decide +kernel
theorem c805tlr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tlr.values = true := by
  decide +kernel
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c805tll c805tlr (by decide +kernel) c805tll_closed c805tlr_closed
theorem c805trl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trl.values = true := by
  decide +kernel
theorem c805trr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trr.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c805trl c805trr (by decide +kernel) c805trl_closed c805trr_closed
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 15788853537
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf03c3c3f0f0303c000c003f003fc0f03c
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0340ff1fc03403fc003f030fc0f3f000f1
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8303e0f0fbf3cdffc37f0cdff337ffcd
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff3cffcff033c00cfc033cc0cf0ff
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 15788869537
noncomputable def c807tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0c3f0fc3c3ccf0ff3c0c0f0f03c000c003f003fc03c3c
noncomputable def c807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cdfff37ff0dfc337fccdfc037fc0d00ff000f103fc7f30d
noncomputable def c807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c807tll c807tlr
noncomputable def c807trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc03ff00c3ffe3c00ff0033ccf8ff3e3c0f83c3e3f0f833fe
noncomputable def c807trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3ffffffc33c3fcfcfffc30ffcc3fcc0cff03ffc0ff3c3
noncomputable def c807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c807trl c807trr
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c807t⟩
theorem c807tll_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tll.values = true := by
  decide +kernel
theorem c807tlr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tlr.values = true := by
  decide +kernel
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c807tll c807tlr (by decide +kernel) c807tll_closed c807tlr_closed
theorem c807trl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807trl.values = true := by
  decide +kernel
theorem c807trr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807trr.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c807trl c807trr (by decide +kernel) c807trl_closed c807trr_closed
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 15788893537
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc3cff3f0fc0cff3f3fc003f0303cfc0f003f0000c3f03003fc0f0fc
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff3c00c33fe0fff8f0ffffff7f0fdfcff7f03d003c40ff13c3f4303e
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 15788917537
noncomputable def c809tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ada00522b0002d2379a4000b78de690a9680148ac0000034de5000046f3794000000006000001a6f180000179bc60000280069a4
noncomputable def c809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5c6f1bb45b560a46ed0054c6f1bb44b571bc6ed00548291bb46adb48de2b0a96de378ac6adb78de2b12d58291bb4
noncomputable def c809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727680514220) c809tll c809tlr
noncomputable def c809trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29a6f48e2a5b48dd734a96de375cd000a0001239ab6de375c50001378ca05ab680145c56adb48dd714a9680065cd
noncomputable def c809trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5c6f16df4b560a45b7d6d582916df4b571bc5b7c054c6f36bf01520000c0d2d58000a1b0152034dafd6d58000a53
noncomputable def c809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770110606) c809trl c809trr
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x178de91b80148de6034e3788291bcde69bc0030000), (unpackWindows 7 3 5 0xd5b4a96adab4b5602a40028000), c809t⟩
theorem c809tll_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tll.values = true := by
  decide +kernel
theorem c809tlr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tlr.values = true := by
  decide +kernel
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727680514220) c809tll c809tlr (by decide +kernel) c809tll_closed c809tlr_closed
theorem c809trl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trl.values = true := by
  decide +kernel
theorem c809trr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trr.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770110606) c809trl c809trr (by decide +kernel) c809trl_closed c809trr_closed
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 15788933537
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff000f13cff00ffc0fff000fc3c3f00ff0000c003f00c0f033fc
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0ffffff4303efc0f7f0fdfcff433fe
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 15788941537
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff7f03d3c3f7f0fd003f000f1000c003f00c0f00ff1
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0ffffff4303e03ff43ffd3fff433fe
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 15788957537
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033c3fff03d0c0f833fe003f000f1000c003f00c0f00ff1
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 17068805537
noncomputable def c813tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ada004a2b0002ca358a4000b58d6290a9680128ac00000345e5000046b1794000000006000001a2f180000158bc60000280068a4
noncomputable def c813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5c6b1ab45b560946ad0054c6b1ab44b571ac6ad00548251ab46adb28d62b0a96d6358ac6adb58d62b12d58251ab4
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727672117420) c813tll c813tlr
noncomputable def c813trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa96d6355c66ada0049718a96ca355c66adb28d5718002d62f48e0001178ca04002800048e000a68bd238a9680065c6
noncomputable def c813trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5c6b16d74b560945b5d6d582516d74b571ac5b5c054c6b16bf01520000c0d2d5800091b01520345afd6d5800094b
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835786261958) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1aca3500251ac412880d1ac5e68bc0030000), (unpackWindows 7 3 5 0xd5b4a96adab4b5602a40028000), c813t⟩
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tll.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlr.values = true := by
  decide +kernel
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727672117420) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trl.values = true := by
  decide +kernel
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trr.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835786261958) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 18348805537
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c03f030f00fc
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3fccfe03c43f130f8ffe
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 20908805537
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe30f8cfef00c0f10ff0ffc03f00300fc0c3c33f03f1
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 22188869537
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf8ccd03c43f13f3433c3cf03f000c00f030f00fc
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffff0fc3ffcfccc3f30fc0333f8ffefc0cfc3
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 23468805537
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc0333f8ffef0fc0f10fc4c3c00c03f003f0c3e
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 24748805537
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0fc4c3e3cf8f3c03f03f000c033030f00f1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 428853557
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc3e3cfbc033cf00f100c033030f00cd
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 429181557
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4f3c00c0c3cf0f3f3c
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d003700d30340f1ccc4f31fcc70f1
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080cdcc34f0dfc370cd
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cc3efc08cc2f308f3e
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 429341557
noncomputable def c821tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4331c0c7f3c00c4c31ccf3c3c0cf303c00c003c30f0f3c
noncomputable def c821tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0c34c0df03730d0034cf1f3c40f13cc7f31c3c700d
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c821tll c821tlr
noncomputable def c821trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc308cc2fc0b3023c080c2f00b002300bccdc334ccd0008302
noncomputable def c821trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff033cf833eccf8c3e00fb03ef0fbf3e
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tll.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tlr.values = true := by
  decide +kernel
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821trl.values = true := by
  decide +kernel
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821trr.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 429821557
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf3e3308c3ef00c33103c433c00c0c3c3cf00cd
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 430141557
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0ccc33cf8c3e0cfbc03033433103c433c00c0c3c3cf0cc2
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 430781557
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d03c7cf1303433100c7c313cf003030f3c3cfcf3f31
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cf3e30fbc3efcf8cf23ccbf3230c80cd3337ccdf0cbcf2
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 430941557
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3c37f0df03400d303430d0cc7f3c00c7c3c00c0c3c3cf00f1
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3fcfbc3e3cfbc03f3cbf3233cbc32f334c323cc8c3e
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 429189557
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030c08c3e03c403030f00cd
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 429349557
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c0c200f8c3e03c40cd00c003c30f0302
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 429509557
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f30fc0330f8f3efc0c0f10334c3c00c03303cf0302
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 429829557
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc3e3cfbc0303c40cd00c0c3c3cf0302
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 429989557
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cc3e0c08f023cf800200340cd00c403030f0f3c03c4c02
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 430149557
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00c0cd0008f3c00c0c3c03c4302
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 430309557
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc33cf8003f00c0cd0c08f3c00c0c3c03c4c3e
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 430629557
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3cd0cc8c3e30f00f100c0cf03fc00cd
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 430789557
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c40cd0cf0f3c00c0c3cf0f3f3c
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc03fc0ccc30cf8f3e0cc8c3ef0fbf3e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 430949557
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f10334ccd0cf0f3c00c0c3cf0f3f3c
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc03fc0ccc30cf8f3e33c8c3ef0fbf3e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 431109557
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fc0330f8f3efc0c0f1033433c00c0c3c3cf0332
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 431589557
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc3e3cfbc0303c40cd00c0c3c3cf0332
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 431749557
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf0303c80cd0cc8f3c00c0c3c03c43f2
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 431909557
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f30fc0330f8f3efc0c0f10334c3c00c03303cf0332
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 428877557
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf3ef00c30303c40cd00c0c3c3cf0c3e
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 431461557
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4cfc00c0c3cf0f3cfc
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3230f8ffd33f7cfd0ff7ffd
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 2988933557
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d003f40ffc003c40ff13cfc0fff0000c0f0f000fc0303c
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c00cf0cf0fff4303ef0ff433fdf3ff433fe
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
