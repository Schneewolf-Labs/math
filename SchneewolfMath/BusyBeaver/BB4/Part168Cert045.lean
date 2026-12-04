import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2592M : Machine 4 := unpackMachine4 11273501217
noncomputable def c2592tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x32150e6ce487400006dd0c50100001b757140400001c90c501521500000140400000000c50100001b2431404c30c39b7573000030e6dd5cc0030c39b7573000000e6dd0c0000000000030000000e1c90c00000039b2430000000e6dd5cc0014a00000501
noncomputable def c2592tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x30c30739184e4000c3874613900c30739184e4c8540001e13900c31b75764c4c30c6dd5d93152150000784e400006dd5d93100c64e6de64a4c31939b7992900014e6de64a4014a1ce6de2500529b39b789400053877992900064e6de64a4000c6dd5d931
noncomputable def c2592tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1419165949477) c2592tlll c2592tllr
noncomputable def c2592tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1928739b79d4c85439b3926d00528739b79d4c3216ce4995130c847392654403216ce499513215001ce49b548546ce6e13952150739b84e4c8546ce6e13930c30e6d184e4c30c6ce4613900030e6d184e4030c39b4613932150739b84e403211ce49951
noncomputable def c2592tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x39b39b328548400005078000500739b2a00000744e3058000539b24a0e00014e6dd283800006d138c16000140000283a15050000070200000e6ce1c08c64a6ce6de7500529b39b79d4064a6ce6de7514a1400001c08000538724a0e
noncomputable def c2592tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218021614771829) c2592tlrl c2592tlrr
noncomputable def c2592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3351901397305) c2592tll c2592tlr
noncomputable def c2592trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x30c84e6ce6d4a152100739b5200c84e6ce6d48032100739b523216401ce4528c85939b3914a30c8401ce6d4803216ce6d44600c84739b5118c3211ce6d44630c8401ce5118030c39b39b3230c30e6ce6cc803216ce1d44630c84e6ce5118c3216ce6d446
noncomputable def c2592trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1965b39b45e8c6591ce6d17a00565b39b45e801591ce6d17a85484e6ce51b801596ce1d17a01964739b45e8c30c6d138c6600031b44e3198030c6d138c6630c64e6dd2978000539b74a5e00064e6dd2978031939b74a5e00001b44e319a15210073946e
noncomputable def c2592trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586182399597394) c2592trll c2592trlr
noncomputable def c2592trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x30c847391399c000538744e6700c847391399c030c6ce6dd3300001b39b74cc000c6ce6dd3330c31b39b74cd48540001ce17005280007385cc8540001ce1700001b387240c000c39138c8600c30e44e3218c30c39138c8600001b39b240c00001ce6ce17
noncomputable def c2592trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x148546ce6ce8730c31b39b3a1cc8546ce6ce8700031b39b3a1cc8541ce6ce8752150739b3a1c030c6ce6ce8700c30739b3a1cc31939b44e6700030739b3a1c001939b44e6730c85b391399c000539b44e6700c64e6d1399cc30c1ce6ce87
noncomputable def c2592trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3442095705703) c2592trrl c2592trrr
noncomputable def c2592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218087381455226) c2592trl c2592trr
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 52507679538) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x39b75b39b1ce6ce6d16ce44739138744e6ce00738e6c938725b3870001c0000), (unpackWindows 14 3 6 0x85484c32100c84c31900c64001952150c85430c30030c00030014a000140000), c2592t⟩
theorem c2592tlll_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlll.values = true := by
  decide +kernel
theorem c2592tllr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tllr.values = true := by
  decide +kernel
theorem c2592tll_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1419165949477) c2592tlll c2592tllr (by decide +kernel) c2592tlll_closed c2592tllr_closed
theorem c2592tlrl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlrl.values = true := by
  decide +kernel
theorem c2592tlrr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlrr.values = true := by
  decide +kernel
theorem c2592tlr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218021614771829) c2592tlrl c2592tlrr (by decide +kernel) c2592tlrl_closed c2592tlrr_closed
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3351901397305) c2592tll c2592tlr (by decide +kernel) c2592tll_closed c2592tlr_closed
theorem c2592trll_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trll.values = true := by
  decide +kernel
theorem c2592trlr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trlr.values = true := by
  decide +kernel
theorem c2592trl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586182399597394) c2592trll c2592trlr (by decide +kernel) c2592trll_closed c2592trlr_closed
theorem c2592trrl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trrl.values = true := by
  decide +kernel
theorem c2592trrr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trrr.values = true := by
  decide +kernel
theorem c2592trr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3442095705703) c2592trrl c2592trrr (by decide +kernel) c2592trrl_closed c2592trrr_closed
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218087381455226) c2592trl c2592trr (by decide +kernel) c2592trl_closed c2592trr_closed
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 52507679538) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 11273509217
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf033ccc0cf0c03803320ccc833ce333340ff130334c031000c003f0003c73032
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 11273541217
noncomputable def c2594tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555d87ca50000748ca04aacb2ec99d2ab30bb26769ba00002810000000060000030e918001540000a040000003281
noncomputable def c2594tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1599dd97db19ee8765f6c69ba1d97db1565d765f6c55999d97db19ee8001f6c69ba0007db1565c765f6c5dba1d97db1
noncomputable def c2594tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042793852337) c2594tlll c2594tllr
noncomputable def c2594tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ba5d97dc1a6e9785f6c67ba1d97dc1a6e8765f705dba5e17db19ee9765f6c69ba5d97db15667785f6c67ba5e17db1
noncomputable def c2594tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03b2ea8002b0e950edd36000287800042ec3822a8a0000e0b74280003820000cbb0e08002800050e
noncomputable def c2594tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2867525680577) c2594tlrl c2594tlrr
noncomputable def c2594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042891959729) c2594tll c2594tlr
noncomputable def c2594trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ed80eca5ecbb6cbb2f4b33db2ecbd2dd36cbb2f4b33d80ecbd22ab2cbb2ee8aacb2ec74ecbb603b2f4b74d80ecbd2
noncomputable def c2594trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xccf6cbc297b33dc2eca5edd370bb297b74db2eca5edd3603b297b2edb2eca5eccf6cbb297b2edc2eca5e
noncomputable def c2594trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3521203063390) c2594trll c2594trlr
noncomputable def c2594trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15971d9766f0000765d85c0005e176170155765e19e7ba00076170001761d20c055000761776e8001d85e9ba0007617
noncomputable def c2594trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6e9765d9bddba5d9766f9ee9765d9bd5975d9766f76e8765d9be7ba1d9766fa6e8765d9bd599dd9766f
noncomputable def c2594trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484344882799) c2594trrl c2594trrr
noncomputable def c2594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3800428382814) c2594trl c2594trr
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724503466) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1785eecb9d9765e10bb197600ec61d3761c0038000), (unpackWindows 12 3 5 0xdd3799ef2ed9559a6e93dd1dba2b33565c02a80028000), c2594t⟩
theorem c2594tlll_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlll.values = true := by
  decide +kernel
theorem c2594tllr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tllr.values = true := by
  decide +kernel
theorem c2594tll_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042793852337) c2594tlll c2594tllr (by decide +kernel) c2594tlll_closed c2594tllr_closed
theorem c2594tlrl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlrl.values = true := by
  decide +kernel
theorem c2594tlrr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlrr.values = true := by
  decide +kernel
theorem c2594tlr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2867525680577) c2594tlrl c2594tlrr (by decide +kernel) c2594tlrl_closed c2594tlrr_closed
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042891959729) c2594tll c2594tlr (by decide +kernel) c2594tll_closed c2594tlr_closed
theorem c2594trll_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trll.values = true := by
  decide +kernel
theorem c2594trlr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trlr.values = true := by
  decide +kernel
theorem c2594trl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3521203063390) c2594trll c2594trlr (by decide +kernel) c2594trll_closed c2594trlr_closed
theorem c2594trrl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trrl.values = true := by
  decide +kernel
theorem c2594trrr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trrr.values = true := by
  decide +kernel
theorem c2594trr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484344882799) c2594trrl c2594trrr (by decide +kernel) c2594trrl_closed c2594trrr_closed
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3800428382814) c2594trl c2594trr (by decide +kernel) c2594trl_closed c2594trr_closed
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724503466) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 11273549217
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c80ff1303f4ccfd003c4c0f1000c003f0300c4ccf1
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c0cf33033c0ccfcc03b330e0cccb33320c03833ce
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 11273573217
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfd30ff400f103fc4c0fd03fc03ff0000c003f00cfc0c031
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c3fce033ccc0cf0ccc8300e33ff7303200cc833ce
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 11273581217
noncomputable def c2597tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x87687767ae6f781dd9eb967687767ae69da0007eb96768001fae61da0007eb901587767ae405565c7da50000748ca04b783b2e99da7680000a0400000001800000e3a460005500002810000000ca04002b8fbba9
noncomputable def c2597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb7bbb2ecc2000a03bb2a8002bb2ecb2000ae3a54380003b2e382000a000143bb4e8000a1e2a8a0000e0a9da65d9eb9016f974ef059da65d9eb901599767ae6f7865d9eb987699767ae7b428000382
noncomputable def c2597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876048776889) c2597tll c2597tlr
noncomputable def c2597trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154001dc5c05be5c786e0001971d20ef0ebb2ea66ed3a03ba998acebb2ea66ed3aecba998ace80eea66ed3aecbb348002bb2e65e2b3aecbb348ace80eecd2bc3a03bb34bb4e80eecd2bc3aecbb34af0e80eea66
noncomputable def c2597trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29da65d977767699765dde1da65d977701599765dde1da1dd9777a7687765ddef7865d9777bde07765ddc05be5d975f01587765ddc0001dd97178768001dc5e9da000771700019765c5d9da1dd9777
noncomputable def c2597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776505878295) c2597trl c2597trr
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789128079438) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcbb27765d9700ee71d3971c0038000), (unpackWindows 13 3 5 0x769dbc3a5674b7b80b7a7690ed19da5ef0015802a80028000), c2597t⟩
theorem c2597tll_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tll.values = true := by
  decide +kernel
theorem c2597tlr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tlr.values = true := by
  decide +kernel
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876048776889) c2597tll c2597tlr (by decide +kernel) c2597tll_closed c2597tlr_closed
theorem c2597trl_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597trl.values = true := by
  decide +kernel
theorem c2597trr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597trr.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776505878295) c2597trl c2597trr (by decide +kernel) c2597trl_closed c2597trr_closed
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789128079438) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 11273589217
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303200cc8ccfd30ff4cffd003c40ff1000c003f0300c4c0fd
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0cf33033c0ccf0c03833ce03cc833f20ffc83fce
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 11337453217
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c37303200fc4c3f130034c031003c700f0000c30030c33c0c0f1
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccfcf3380cf33033c30cecc338300e0cccb3332cc0383cce
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 11337493217
noncomputable def c2600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf130cc4cf31300c43f30cfcc0cc310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd33334c3cd30334cf0d003340ccd33034cff13003403f1033c4ccf130fc4c30d
noncomputable def c2600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2600tll c2600tlr
noncomputable def c2600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c03b33f2cffcb300ecc3c83f32cfcc83332cf0c80332ccccb3cf2
noncomputable def c2600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c0cf33033ccccfccf383ccecf33830ce0fc3b3f0ecc33b3fce
noncomputable def c2600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2600trl c2600trr
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2600t⟩
theorem c2600tll_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tll.values = true := by
  decide +kernel
theorem c2600tlr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tlr.values = true := by
  decide +kernel
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2600tll c2600tlr (by decide +kernel) c2600tll_closed c2600tlr_closed
theorem c2600trl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600trl.values = true := by
  decide +kernel
theorem c2600trr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600trr.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2600trl c2600trr (by decide +kernel) c2600trl_closed c2600trr_closed
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 11337573217
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4ccfd300f403f103fc4c33d300c40ff00ffc03cf0000c030f00cfc000f1
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033c0ccf0ff383cce0cf380cf30c03803320ccc8cffd30ff40ffdcc0c830ce
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 11401445217
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cf0333c0cf303fc8300e03fcc03320ccc800f1000c0c031cc0c803f2
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 11465445217
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033c0ccf033cc03f303fcc03320ccc800f1000c0c031cc0c8300e
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 11593453217
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf03fc0c0cff33830330c8c0e333b303
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 11593477217
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0343f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf03fc0c0cf000c3033038ccef33b303
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 11593509217
noncomputable def c2606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c7031ccc70f10fc00f0c3c033000c3030ccc33f0
noncomputable def c2606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c0efccbc323cc8cf2cf3730dc337ff1cfc4ff1c034c32
noncomputable def c2606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2606tll c2606tlr
noncomputable def c2606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f303000cfceff38cce3c3bf0ef33b003
noncomputable def c2606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f30f3c3fc0fc03cc0f0c3ff0f
noncomputable def c2606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2606trl c2606trr
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2606t⟩
theorem c2606tll_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tll.values = true := by
  decide +kernel
theorem c2606tlr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tlr.values = true := by
  decide +kernel
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2606tll c2606tlr (by decide +kernel) c2606tll_closed c2606tlr_closed
theorem c2606trl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606trl.values = true := by
  decide +kernel
theorem c2606trr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606trr.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2606trl c2606trr (by decide +kernel) c2606trl_closed c2606trr_closed
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 11593557217
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c40f000c3030c3c30f1
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcc0cf03fc0fcce300fc0e30c8c0e3338303
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 11593589217
noncomputable def c2608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c7031ccc70f10fc00f0c3c033000c3030ccc33f0
noncomputable def c2608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c0ef3c8f3233c8ff2cff733dc3f7ff1cfc4ff1c0f4c32
noncomputable def c2608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2608tll c2608tlr
noncomputable def c2608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f303000cfceff38cce3c3bf0ef33b003
noncomputable def c2608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3f30f3c3fc0fc03cc0f0c3ff0f
noncomputable def c2608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2608trl c2608trr
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2608t⟩
theorem c2608tll_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tll.values = true := by
  decide +kernel
theorem c2608tlr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tlr.values = true := by
  decide +kernel
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2608tll c2608tlr (by decide +kernel) c2608tll_closed c2608tlr_closed
theorem c2608trl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trl.values = true := by
  decide +kernel
theorem c2608trr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trr.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2608trl c2608trr (by decide +kernel) c2608trl_closed c2608trr_closed
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 11657445217
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c303cc0cf03c3c4c3200c303103c4c0e
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 11721453217
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c80f2c3cb0f100c303103c400d
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcf0cfc3033cf03c338303cc0c3c3
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 11721493217
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8c0e0034c3203cb0f133c703100c303003c7cf1
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcf0cfc3ff0cf03fc0c303033b0cecc0c3c3
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 11913445237
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c40c0c000c00330c0cc0cc0c
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c3303ccc0c330ecc0c8300ecc03b330e
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 11913445257
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3cb3f320c3cb3c32003c73032cccc80f3100cc4c331300c40030030c00c0c330c4cf31
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3ccccf0fc0cc0cf00f3c33030c0383c0e0ffcb3cf20cfcb33f2cffc80f03
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 11913445297
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f32cc3cb3c32003c73032cccc8cc3130cc40c0c000c00c30300c4cf31
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fc0cc0cf3333c03030cc0c300eccfcb3ff20f0380f03
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 11913445337
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33332cfcc800f1cc0cb3c32330c4c331000c00c0c300c4cf31
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0c0383c0ecf3cb33f2cffc83303
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 11913445357
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0cb3332cc0c800f10c0c83c3230cc4c031330c40c0c000c00c30000c4cf31
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3033c3f030033ccccf00c0c300e0f03b33f2cc3cb3cf2cffc83303
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 11913445377
noncomputable def c2617tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d032810155b859d9005500002810000000ca040001e167140000000060000038e8180000158206000007616714
noncomputable def c2617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438aa2800038200010b38e095996e166b90155671f2840553ab0ca156647859ae559976166b9
noncomputable def c2617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68170369) c2617tll c2617tlr
noncomputable def c2617trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ab0403cc9b0dc376b326d7b0dda0001671d00caacd9d5ec2000b5821438aacc2ce91e000b0b3aaab32680f0dda
noncomputable def c2617trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x154eaf619d599761b8372ab30dc2d2d5991e1b8370001675605c00280f0b2b000b5ec2cad5996e1b837
noncomputable def c2617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817044503) c2617trl c2617trr
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730760462) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x1d5ef61bdc36786fb0b6e163c2d6756bd84370756003c2167560871d1671c0038000), (unpackWindows 5 3 5 0x1559566402a80028000), c2617t⟩
theorem c2617tll_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tll.values = true := by
  decide +kernel
theorem c2617tlr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tlr.values = true := by
  decide +kernel
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68170369) c2617tll c2617tlr (by decide +kernel) c2617tll_closed c2617tlr_closed
theorem c2617trl_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617trl.values = true := by
  decide +kernel
theorem c2617trr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617trr.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817044503) c2617trl c2617trr (by decide +kernel) c2617trl_closed c2617trr_closed
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730760462) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 11913445397
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccb30f2cc0cb3c32cccc8c33133cc4c031000c00c0c330c400f1
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0f0380003ccfcb3ff20c0383303
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 11913445457
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cb30f23c3cb3332cc0cb3c32cfcc83f310ccc4cf31330c40030030f0c03130cc400f1
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cf33f3ccccf03c3cc0cf30f3c33030f0380c033ffcb33f23cfcb3ff20c0383f03
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 11913445477
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccb3f320cccb3032cf0cb333233cc4cc3130cc40c3c000c00c30300c400f1
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0fc0cc0cf3333c3c0e00c0f3ff2cf3cb33f20c0383303
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 11913445497
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c300e0cc0c00f1000c00c3c300c73032
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 11913445557
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33332cfcc800f1cc0cb3c32330c4c331000c00c3c300c4cf31
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0c0383c0ecf3cb33f2cffc83303
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 11913445597
noncomputable def c2623tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf40ca040553e4faa101540000a055565e127d465597849f500000003281655927c9f5005549f27d4555927c9f5000049f27940000000060000049e818000007849e500555e127d4
noncomputable def c2623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb27a1438aaac9f263e2a8a0000e095565ef0ac965597bc2b24002800050e55587bc2b2555600f0ac9655803c2b25556424fac95558f93eb259563e4fac96559093eb259561ef0ac9
noncomputable def c2623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22886546081) c2623tll c2623tlr
noncomputable def c2623trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb093e4ac00280f092b0154001e05c0003e4f4030001093d00c002be4f92bab2a7bdef0aaca8007bc2ab2a03def08aaade1263e2aaa78498faaca9e1263eab2b78498faacadef7bc2
noncomputable def c2623trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15565ef785765597bde15d5561ef7857555803de15d95600f785765587bde15eaca9ef09332aab7bc24ceacac24f933ab2af93e4ccaaac24f9332aaa7bc24ceacadef0933
noncomputable def c2623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733028350259) c2623trl c2623trr
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2940653741630) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f7b9ef701ef7848f0949f2bde07bc0078424f7c9f27a00038000), (unpackWindows 7 3 5 0x15654aaab2ac555802a80028000), c2623t⟩
theorem c2623tll_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tll.values = true := by
  decide +kernel
theorem c2623tlr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tlr.values = true := by
  decide +kernel
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22886546081) c2623tll c2623tlr (by decide +kernel) c2623tll_closed c2623tlr_closed
theorem c2623trl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trl.values = true := by
  decide +kernel
theorem c2623trr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trr.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733028350259) c2623trl c2623trr (by decide +kernel) c2623trl_closed c2623trr_closed
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2940653741630) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 11977453217
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d303c40cf1333c4c031000c00330c0cc000f1
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c3303ccc0c330ecc0c8300ecc03b330e
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 11977493217
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33332cfcc80c0dcc0cb3c3230cc4cf31000c0c031330c400f1
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0c0383c0ecf3cb33f2cffc83303
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 11977573217
noncomputable def c2626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33133cc43ff0300c4cc310f3c033f0000c000f00c3c00ff0
noncomputable def c2626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4cf3d303f4ccfd030f4cc3d00fc40ff1300f4c33d
noncomputable def c2626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2626tll c2626tlr
noncomputable def c2626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff20c03b30f2cf3cb33f2cf0cb333203ff4cffdcc0cb3f32
noncomputable def c2626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf0ff3833030c3383cce0cf383f03
noncomputable def c2626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2626trl c2626trr
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2626t⟩
theorem c2626tll_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tll.values = true := by
  decide +kernel
theorem c2626tlr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tlr.values = true := by
  decide +kernel
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2626tll c2626tlr (by decide +kernel) c2626tll_closed c2626tlr_closed
theorem c2626trl_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626trl.values = true := by
  decide +kernel
theorem c2626trr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626trr.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2626trl c2626trr (by decide +kernel) c2626trl_closed c2626trr_closed
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 12041445217
noncomputable def c2627tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303203cc4cf31003c40331000c0c031330c4c331
noncomputable def c2627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb30f20f3cb3f32cf0c80332cccc830f2
noncomputable def c2627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2627tll c2627tlr
noncomputable def c2627trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c3c0e0cc0c300eccfc83ff2cffc80c0e
noncomputable def c2627trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3ccccf0030c0cc33033c03cf
noncomputable def c2627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c2627trl c2627trr
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2627t⟩
theorem c2627tll_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tll.values = true := by
  decide +kernel
theorem c2627tlr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tlr.values = true := by
  decide +kernel
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2627tll c2627tlr (by decide +kernel) c2627tll_closed c2627tlr_closed
theorem c2627trl_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627trl.values = true := by
  decide +kernel
theorem c2627trr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627trr.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c2627trl c2627trr (by decide +kernel) c2627trl_closed c2627trr_closed
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 12297445217
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cffccc0cfcccfc0e0cccf3330c8cf1f3c40f100c3031c3c4c0e
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 12553445277
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0c038030e0cccc00f1000c00ccc300c73032
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 2) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 12553445477
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccccc0cfccc3b300e0cc383333cc0c800f1303c4ccfc000c00cfc300c4300e
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 2) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 12617493217
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c73330000c003300ccc0c031
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cfccc383333ccccf300e3333730320c038330e
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 12617573217
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f103fc4c0fd03fc03ff0000c003f00cfc0c031
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0cf383fce0cccf303230ff40ffd33ff4300e
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 12681453217
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d00c34c0f100fc703f1300c400f1000c30030003c300f1
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033cccce0cccf33330c3380ccecc0c8300ecc03b0cce
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 12681493217
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33332cfccb303200c340f0dcf0c8c33133cc4c031000c00c30330c400f1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fcccc0cf3333c3c0e0333b3ff2cf3cb33f20c0383333
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 12681573217
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccc0cf0cf380cce0f3383fce0c038cffdcc0c8c3fd333f403fd03ff430ce
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 14601445277
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff30e303830e330f0f1c0cb03100c0c0c03c4c32
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 15305445277
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffccf3c038c0e03ff03203c70f100c40303030cccc0c4c32
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 14601445297
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec00c0ff03c70f100c0c0cc0c4c32
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
