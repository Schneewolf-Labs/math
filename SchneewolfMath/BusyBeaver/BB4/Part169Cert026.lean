import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1098M : Machine 4 := unpackMachine4 395517257
noncomputable def c1098tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x5984230036e0756000052a075338d600004230036e07561f7ca9436e07544c8df2a50db81d5130a6108c00db81d580052a50db81d51300000020753383000000000036e04052358a1c0000003000000000000000c00014a1c0000003006235870000000c0057ca9436e07544c
noncomputable def c1098tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x188d66000db8108c2988d600024e6251f7ca6000db8108c0052980036e0423057ca6000db8108c8df2980036e04230a6235a075338d605988d681d4ce358237df2a075338d6015f7ca81d4ce3581f7df2a075338d606237ca81d4ce358188d69400000d46c
noncomputable def c1098tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6177745485925728) c1098tlll c1098tllr
noncomputable def c1098tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x5988d60000036c74000015d4ce35f2942358a0000036c7635a55000000090d00014a0000036c74a6235800000db1d000000000003140637df29b809398946237ca6e024e625057df29b8093989400014a6e024e6250015f29b809398947df7ca6e024e6250000001d4ce0c501
noncomputable def c1098tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x237ca6036e02633914a62375338d7d6457ca6036e0263396235980000098ce4014a6036e0263397df2980db8098ce588df7dd4ce35f292988df75338d7ca5f7df7dd4ce35f290057df75338d7ca457df7dd4ce35f298df7df75338d7ca566237dd4ce35f29
noncomputable def c1098tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 96607989358377) c1098tlrl c1098tlrr
noncomputable def c1098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1612910440433817748) c1098tll c1098tlr
noncomputable def c1098trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x42358a0000001c096623580000007028d66100db81d4e3452984036e07538d7ca6100db81d4e340005280000007028d66100000db8e0452984000036e3817ca6100000db8e05f2a55000db809758d662375338d7d6452a55000db809750000100000db8e0400004036e07538d
noncomputable def c1098trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x188df7e075338a362988df81d4ce28d9f7df7e075338a360057df81d4ce28d857df7e075338a368df7df81d4ce28d852988c00db816267ca6230036e05898000016075338a0e0108d60000002839842358000000a0e8d6623000000589800057e075338a36
noncomputable def c1098trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1374389537294) c1098trll c1098trlr
noncomputable def c1098trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x4235800036e02b6108d60000db80aca6235800036e58229842300000359b966108c00000d66e0000050000db80ae37df29b81d4e53a6237ca6e075394e857df29b81d4e53a00014a6e075394e8015f29b81d4e53a7df7ca6e075394e800108c00000d66e
noncomputable def c1098trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1f2988c00036e05b8d66230000db816e37ca9436e024e5315f2a50db809394df7ca9436e024e5314a6230000db816d88d661b81d4ce436235a5000009394df7ca61b81d4ce430052986e0753390c57ca61b81d4ce438df2986e0753390c014a9436e024e53
noncomputable def c1098trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 118142324291) c1098trrl c1098trrr
noncomputable def c1098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1612913053730572854) c1098trl c1098trr
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2245476373280022361) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x36e00db81d0000db6e075381d4ce0db809000009000003000000), (unpackWindows 41 4 6 0x6235a58df2a57df2a515f2a50052a58d66237ca62314a6235984232984230004235988df2988df6237df8df7df7df7df15f7df0057df00015f6235988df2987df29815f2980052985988d62988d66108d60108d68d66107ca61014a6100000106237ca8df7ca7df7ca15f7ca0057ca42358a00014a000005000000), c1098t⟩
theorem c1098tlll_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlll.values = true := by
  decide +kernel
theorem c1098tllr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tllr.values = true := by
  decide +kernel
theorem c1098tll_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6177745485925728) c1098tlll c1098tllr (by decide +kernel) c1098tlll_closed c1098tllr_closed
theorem c1098tlrl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlrl.values = true := by
  decide +kernel
theorem c1098tlrr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlrr.values = true := by
  decide +kernel
theorem c1098tlr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 96607989358377) c1098tlrl c1098tlrr (by decide +kernel) c1098tlrl_closed c1098tlrr_closed
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1612910440433817748) c1098tll c1098tlr (by decide +kernel) c1098tll_closed c1098tlr_closed
theorem c1098trll_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trll.values = true := by
  decide +kernel
theorem c1098trlr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trlr.values = true := by
  decide +kernel
theorem c1098trl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1374389537294) c1098trll c1098trlr (by decide +kernel) c1098trll_closed c1098trlr_closed
theorem c1098trrl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trrl.values = true := by
  decide +kernel
theorem c1098trrr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trrr.values = true := by
  decide +kernel
theorem c1098trr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 118142324291) c1098trrl c1098trrr (by decide +kernel) c1098trrl_closed c1098trrr_closed
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1612913053730572854) c1098trl c1098trr (by decide +kernel) c1098trl_closed c1098trr_closed
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2245476373280022361) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 395517277
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8bae745c0822eb9d1700a8b8e745c0822e39d17000eb8e745c00000b9b06000000e7471400000000600a838000180820e00006000002e74714
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x544e8b9ddbc113a2e7740004d832810150000e676f04000399d822f3a2e1300ebce8b84c822e000e1300eb800384c2a2f3a2e1300000003281
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63265260992) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d782e7442e015145ceec91780e7442e75e039d10b91782e7442e45e00001039d78000040e01500000e0af040000382000a0001038002ae6c40e
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x145cd8ec002d173a2345e145ce88dd785173a23000a01ce88d1780073a23001c01cef4af045173bd2001d45cef49d780073a23
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3230889622482) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961408989) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5ce839d28b980735cd93a2c0018000), (unpackWindows 10 3 5 0xebc1172a2eebc1178000ebc1002a00028000), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63265260992) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3230889622482) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961408989) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 395517337
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccfc33ff003c333c30000c33030030c33f30
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c0383c0e0cf0ccc32333f4cffd300c8cf32
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 395517377
noncomputable def c1101tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc61185778a3c618440000283000000d7792143184435de28f000003d7203000000000000c005307000003006184400000c00c61100000a0c
noncomputable def c1101tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14c0d779b6074c8c35e1517186118578545c74c8e15e1517053235de3d45c0001e15de3d2186110000d45c74c8c0003517186110d78545c
noncomputable def c1101tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30290710344) c1101tllll c1101tlllr
noncomputable def c1101tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x574c85779b603186035de6d8186180d779b600053215de6d8053180d779b6031d3035de6d81874c0d779b6075d3035de6d81d3180d779b60
noncomputable def c1101tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61845785785e1861885779b606184400d785e1d31885779b6061d3215de6d81d74c85779b6014c6215de6d80c61885779b60
noncomputable def c1101tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219131470650208) c1101tllrl c1101tllrr
noncomputable def c1101tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95984155073376) c1101tlll c1101tllr
noncomputable def c1101tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x15d5de6dd310053000035c7400005de3d71d00015779b74c400000000c5016184400d72a10c6115e15ca846184578572a1000005c80c501
noncomputable def c1101tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x186180000d74561d75779b74c5d75d5de6dd313186000035d14575d5de6dd3174c75779b74c4c61d5de6dd3161875779b74c4c75d5de6dd31
noncomputable def c1101tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91385594567985) c1101tlrll c1101tlrlr
noncomputable def c1101tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x53185de6dd6131d31779b7585874c5de6dd6175d31779b7584014c5de6dd616186035e15d14c618857857456186215e15d14574c5de6dd61
noncomputable def c1101tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31860000044a800053d720c0e00531e3d78c8800005de4870231861779b758586185de6dd610053000001c08000500000c0e
noncomputable def c1101tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 513576584797537) c1101tlrrl c1101tlrrr
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217806607505221) c1101tlrl c1101tlrr
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217776320268932) c1101tll c1101tlr
noncomputable def c1101trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc618000298463186215de44a853180002984674c60000a611986185e15d12a3186000d744a986180035d12a31861785744a8c6180d77912a
noncomputable def c1101trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x53185de2984674c6215ca6118c618857298466186215ca611986180d72984614c6035ca6119d3180d7298463186035ca6118531885729846
noncomputable def c1101trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428912614217798) c1101trlll c1101trllr
noncomputable def c1101trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x186180d785152618600003454853185de3d15274c6035e1454986185e1518463186000d461198618003518463186178546119d3180000d152
noncomputable def c1101trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31d7435de31b9861d0d778c6e15d7435de31b9d31d0d778c6e6186215e14548015d0d778c6e14c7435de31b8c61d0d778c6e
noncomputable def c1101trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 513577248641362) c1101trlrl c1101trlrr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 513576584517702) c1101trll c1101trlr
noncomputable def c1101trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1875d85778c6e6187615de31b8575d85778c6e31d7615de31b9d31d85778c6e75d7435de31b8015d85778c6e14c7615de31b8c61d85778c6e
noncomputable def c1101trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x75d3178578de8c74c5e15e37a61d3178578de9d74c0035e37a15d3000d78de8c74c0035e37a61d3000d78de8574c5e15e37a
noncomputable def c1101trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518271647845486) c1101trrll c1101trrlr
noncomputable def c1101trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x78f5c80331d3178546239874c5e15188e75d3178546238014c78f5188e31d3000d46239874c0035188e75d3000d46238574c5e15188e
noncomputable def c1101trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x618617857798dd3185e15de63318617857798d86180035de6314c6000d7798dd3180035de633186000d7798c53185e15de63
noncomputable def c1101trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21478366771) c1101trrrl c1101trrrr
noncomputable def c1101trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95983932610702) c1101trrl c1101trrr
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 430308704357486) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428912614052138) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x215e10d78615de0d779785778f5c00d75de3cf5c80000c0000), (unpackWindows 20 3 6 0x75d75875d31d74575d61874c61d74c74531d00575861831861d31814c61d74c61d30c74c15d30014c000140000), c1101t⟩
theorem c1101tllll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllll.values = true := by
  decide +kernel
theorem c1101tlllr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlllr.values = true := by
  decide +kernel
theorem c1101tlll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30290710344) c1101tllll c1101tlllr (by decide +kernel) c1101tllll_closed c1101tlllr_closed
theorem c1101tllrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllrl.values = true := by
  decide +kernel
theorem c1101tllrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllrr.values = true := by
  decide +kernel
theorem c1101tllr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219131470650208) c1101tllrl c1101tllrr (by decide +kernel) c1101tllrl_closed c1101tllrr_closed
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95984155073376) c1101tlll c1101tllr (by decide +kernel) c1101tlll_closed c1101tllr_closed
theorem c1101tlrll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrll.values = true := by
  decide +kernel
theorem c1101tlrlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrlr.values = true := by
  decide +kernel
theorem c1101tlrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91385594567985) c1101tlrll c1101tlrlr (by decide +kernel) c1101tlrll_closed c1101tlrlr_closed
theorem c1101tlrrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrrl.values = true := by
  decide +kernel
theorem c1101tlrrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrrr.values = true := by
  decide +kernel
theorem c1101tlrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 513576584797537) c1101tlrrl c1101tlrrr (by decide +kernel) c1101tlrrl_closed c1101tlrrr_closed
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217806607505221) c1101tlrl c1101tlrr (by decide +kernel) c1101tlrl_closed c1101tlrr_closed
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217776320268932) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trlll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlll.values = true := by
  decide +kernel
theorem c1101trllr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trllr.values = true := by
  decide +kernel
theorem c1101trll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428912614217798) c1101trlll c1101trllr (by decide +kernel) c1101trlll_closed c1101trllr_closed
theorem c1101trlrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlrl.values = true := by
  decide +kernel
theorem c1101trlrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlrr.values = true := by
  decide +kernel
theorem c1101trlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 513577248641362) c1101trlrl c1101trlrr (by decide +kernel) c1101trlrl_closed c1101trlrr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 513576584517702) c1101trll c1101trlr (by decide +kernel) c1101trll_closed c1101trlr_closed
theorem c1101trrll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrll.values = true := by
  decide +kernel
theorem c1101trrlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrlr.values = true := by
  decide +kernel
theorem c1101trrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518271647845486) c1101trrll c1101trrlr (by decide +kernel) c1101trrll_closed c1101trrlr_closed
theorem c1101trrrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrrl.values = true := by
  decide +kernel
theorem c1101trrrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrrr.values = true := by
  decide +kernel
theorem c1101trrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21478366771) c1101trrrl c1101trrrr (by decide +kernel) c1101trrrl_closed c1101trrrr_closed
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95983932610702) c1101trrl c1101trrr (by decide +kernel) c1101trrl_closed c1101trrr_closed
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 430308704357486) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428912614052138) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 395517397
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdcffc00f0c003c73f30000c33030cf0c333f0
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30f0380c030cf0ccf3233ff4c032330c8300e
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 395517477
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4f0fcfc3f000f10fcf0ff3c000c3303003cf3ff3c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0ff00e0cf0cf3c33cfcbf3f2300cbc0320cfc8300e
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 395517497
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0320c03800f1000c3303003cf0c0fd
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
