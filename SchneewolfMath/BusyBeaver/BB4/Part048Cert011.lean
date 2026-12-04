import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1109M : Machine 4 := unpackMachine4 5109588407
noncomputable def c1109tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x238d234074a45e6835a35a00001d798001d234074a45e681e348d01d29179a0000015d28f5ca080000000000000800000001d28f5c2000000050000002820000748000075e60
noncomputable def c1109tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d274a45e54d4000000000028f1500000028f5ca3c540000000000085018e348d74a3d779a0000784000074a7835a36100001d29e0000000a3d708501
noncomputable def c1109tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 544130013007830632) c1109tlll c1109tllr
noncomputable def c1109tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x700074a3e1400001c001d7a14948d68d00075e85a478e348a3d7795351e38d274a45e54d638e349d291795350078d228f5de54d638e348a3d779535
noncomputable def c1109tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d274a3d734a9a35a60000001d260001d200000034a8000000074a3d71e35a35a0000001c08000000000a3c7020000003d728f1c0801d260000001d26
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1312134361752178565) c1109tlrl c1109tlrr
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8502098905240885) c1109tll c1109tlr
noncomputable def c1109trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8e38e32917958d2801e38ca45e5634a1e38e32917958d2800001ca45e5634a8d235a01d28f5cd8748d68001d2913e8d235a00074a44f800078ca45e5634a
noncomputable def c1109trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8e38d274a3d735ea38e348074a44d7a1e38d274a3d735e801e348074a44d7a0078e33d77958d2878e38cf5de5634a8e38e33d77958d2878e348074a44d7a
noncomputable def c1109trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 132832028877642) c1109trll c1109trlr
noncomputable def c1109trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1e374a45e495c78d234001d29a478e348d00074a691c00001c00002923f00748d000000240cd68d6800002581f0001d200000960dc00001ca3d72923f
noncomputable def c1109trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x48d68d00000069dc01d234074a3da5f8e348d01d28f697c78e38ca3d7792571e38e374a45e495e38e38dd291792570078e328f5de495e38e38ca3d779257
noncomputable def c1109trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506771829658199) c1109trrl c1109trrr
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1888593464757586179) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2542517834895281450) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x28f5de74a45e00001d74a3d701d29101d28f00074a28f5ca00000a000000), (unpackWindows 16 4 6 0x8e38e31e38e30078e30001e335a35a8d235a8e38d21e38d20078d20001d248d68d8e348d1e348d00748d000007000000), c1109t⟩
theorem c1109tlll_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tlll.values = true := by
  decide +kernel
theorem c1109tllr_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tllr.values = true := by
  decide +kernel
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 544130013007830632) c1109tlll c1109tllr (by decide +kernel) c1109tlll_closed c1109tllr_closed
theorem c1109tlrl_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tlrl.values = true := by
  decide +kernel
theorem c1109tlrr_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tlrr.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1312134361752178565) c1109tlrl c1109tlrr (by decide +kernel) c1109tlrl_closed c1109tlrr_closed
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8502098905240885) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trll_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109trll.values = true := by
  decide +kernel
theorem c1109trlr_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109trlr.values = true := by
  decide +kernel
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 132832028877642) c1109trll c1109trlr (by decide +kernel) c1109trll_closed c1109trlr_closed
theorem c1109trrl_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109trrl.values = true := by
  decide +kernel
theorem c1109trrr_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109trrr.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506771829658199) c1109trrl c1109trrr (by decide +kernel) c1109trrl_closed c1109trrr_closed
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1888593464757586179) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 3) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2542517834895281450) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 5186388407
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2c00c03dc0f40310000c00c0c40f2
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 5250388407
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2c00c03dc0f40310000c00c0c40f2
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 5506388407
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cb00300c4000300003d
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 5589588407
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7cc000c4c310c00f000000c00f003f00
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fcc0f0c3303c0ce30f4f3d03cb003
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 5621588407
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc7fc00f00fc000c7f003303c000000c003c03cc0
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fcc0f0c3cf0c0f203f833d00f4c3d3cf7003
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 5826388407
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2c0cc03dc0f40310000c00c0c40f2
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 5912788407
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4303d0ccc7303100cc733313f300f0c00f300f0000000030000c3000031
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c330f303ccccce300ccccf3303380cf20033b333d00cf4333d003c80cce
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 5941588407
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b960136754ee589b39d50000dada274ee5800269500000021a540004eb689d3b960000a04003b675b38000f39d6ce0002800040800000000401cb28000100000e26d6ce00000002281
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dcd9d576c0774e755db000f3ad9d1c0038008737000edad9d1c07709b55db01dd39ceab807709b3aae01dcd9ceab800056d13823b9739ce754000010d38201dc0136ab807700005a3
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023735708117) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9d6cdada73ab675136b39cdb3989b3009a00200010000), (unpackWindows 4 3 5 0x1dc772c0038000), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023735708117) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 5947988407
noncomputable def c1118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f000c31
noncomputable def c1118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3fcbff203f83f2c3c8cf2f3cb3f2
noncomputable def c1118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1118tll c1118tlr
noncomputable def c1118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffef3f83fecffbffe
noncomputable def c1118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c1118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1118trl c1118trr
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1118t⟩
theorem c1118tll_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tll.values = true := by
  decide +kernel
theorem c1118tlr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tlr.values = true := by
  decide +kernel
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1118tll c1118tlr (by decide +kernel) c1118tll_closed c1118tlr_closed
theorem c1118trl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118trl.values = true := by
  decide +kernel
theorem c1118trr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118trr.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1118trl c1118trr (by decide +kernel) c1118trl_closed c1118trr_closed
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 5951188407
noncomputable def c1119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f000c31
noncomputable def c1119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe33cbcf203f80f2f3f4ffdfff70f2
noncomputable def c1119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1119tll c1119tlr
noncomputable def c1119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0330fcf3f33ffbffef3f83fecff8033
noncomputable def c1119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf003cc0ff03f0cf
noncomputable def c1119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1119trl c1119trr
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tll_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tll.values = true := by
  decide +kernel
theorem c1119tlr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tlr.values = true := by
  decide +kernel
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1119tll c1119tlr (by decide +kernel) c1119tll_closed c1119tlr_closed
theorem c1119trl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trl.values = true := by
  decide +kernel
theorem c1119trr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trr.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1119trl c1119trr (by decide +kernel) c1119trl_closed c1119trr_closed
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 6146388407
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0fcccc0f2c0cf0f300f4fc000c4f000000c00330033d
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 6210388447
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033303ccf203cb0f2f3c803d33c7cf100c40003003c0cc0c703d
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 6210388467
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303203f70fd00f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03f03330ccc0fffcb3f23fcbcf2c3c8cf20fc8033
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 6210388527
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033303ccf100f40f23033c0c0000c000030031
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 6210388727
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03c03f00f000000c003303c3c
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fcccf0f3cfcc33d03c8ff10cc4cf100f7033
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 7810388467
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4031c0c700c0000c000030c0c
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303f0f200cb03203c8cf2
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 7810388667
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0f0031c0c703c0000c0000f0c3c
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc03303f0f230cbc3203c8cf2
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 8258388667
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80f2f00c0310000c0000f003d
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 8898388667
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3cfcf003130f3c3c0000c0000f033c
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fcf2f0c80f233cbc33
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 7810388687
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0f0031c0c703c0000c0000f0c3c
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fcf203cb0f233c8c03
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 10395988407
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8032c0c8c32c0c403d0000c0000c703d
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc03f00cc0fc038c0e33cbcf2003bc0e
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 12309588407
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fc03cc000c43000000c00f000f00
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc00f303c0f200f4c3d3cf40ce
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 12312788407
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cc000c4c313c03f000000c00f000cc0
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c033003cc0f3cf40f200f4c3d0cf40ce
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 12341588407
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c310f00fc0ff03f003303c000000c003c03cc0
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0fe00cc00f0cf4f3d3cc403d30f40f2
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 12347988407
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403130c4f313c03f000000c00f003cc0
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f0c3cf0f03f80333cf40f20fc800f
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 12351188407
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c3f3003c3fe03c80fe00cccfd00f4c3d00c40003003c0030c4ffd
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 12610388447
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f0003c300f0c3c8c03d003c80033003c40031300c730000000030000c030003d
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 12610388467
noncomputable def c1137tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd000c400f1000f4300c0000030000f0003c0c
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff233cc800f20cfc8cc3230ff4cffd300c8c332
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1137tll c1137tlr
noncomputable def c1137trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3cf33f3cffcf3f33cc0cf3c33ccccf30f3
noncomputable def c1137trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f0303c3c0f0cc3cf0cf
noncomputable def c1137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c1137trl c1137trr
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1137t⟩
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tll.values = true := by
  decide +kernel
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tlr.values = true := by
  decide +kernel
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137trl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137trl.values = true := by
  decide +kernel
theorem c1137trr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137trr.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c1137trl c1137trr (by decide +kernel) c1137trl_closed c1137trr_closed
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 14101588407
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0338c3f3cf403d30f40f2f300f00fc03c000000c000c00031
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 14104788407
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cc0f300f000000c00f003f00
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fcf3d00f4c3d0cf40f2
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 14299988407
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dc0c403dc0f7f00f303c000000c003c00031
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb3323ccbf3230cbc32fcf4032c0c8332
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b30e3c3bf0e303bc0ef3c800ec03830e
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc330ffc3f3c0ff03f338c03f00ccc3
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 14363988407
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333df0f433dc0f703100f4c3df303f003303c000000c003c00031
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c800ec3cbf3203c8cf2cccbc320ccb032fcf403230c8f32
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303300fc03000cccef33b0030338f0efc3830e303bc0ecc3b0ce
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfcc3ff0ff33f00fccc3f30c0c33c0ff03c30f03f
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 14555988407
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7cc000c4f000000c00f003f00
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fc0f20cf4f3d0cc80ce
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 14683988407
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc000c4f000000c00f003f00
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330cc3f0cfc0f20cf4f3d0cc80ce
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 14939988407
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df30003100f4f000000c00f003f00
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3203cbc323cf7f3d00c8332
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330338ccef338f0e303bc0e0c3bf0e
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcf33ccff3333ccc3f
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 15003988407
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7cc000c4f000000c00f003f00
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380f20038032f0f4f3dfcf4332
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1145tll c1145tlr
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcf3fccccf330ffc33f338c33033830e3c3bf0e3338f33
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 14175188407
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310300cc0f300f000000c00f003f00
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f033830330fcf3d00f4c3d0cf40f2
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 14303188407
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2033830300c403d0000c00f000c3d
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 14367188407
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f0338303030c03d30f7c000000c0000c40f2
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 14495188407
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0c0cc3f03c8c3d3cf40ce00c7f00f303c000000c003c0003d
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 14559188407
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0c0cc3f03c8c3d3cf40ce00c7f00f303c000000c003c0003d
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 14623188407
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403100f4c3d3c03f000000c00f003cc0
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0cf0330fc00303c800e0338c03
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 14687188407
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fc0ce3cf40f2000c03df3000313c000003003c00fc00c3d
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 14815188407
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cc0f300f000000c00f003f00
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc0f230f433d3cf40ce
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 14943188407
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d00c403d30f7f003303c000000c003c03cc0
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfcccef338cf2fcf40f20338333
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 15007188407
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d00c403d30f7f003303c000000c003c03cc0
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cffcce0ccc0cefcf40f23338cf3
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 15135188407
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310300cc0f300f000000c00f003f00
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f033833330fcf3d00f4c3d0cf40f2
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 15263188407
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f03c8c3d3cf40ce00c7f00f303c000000c003c0003d
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 15327188407
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df303fc000c4f000000c00f003f00
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3f330fc3333cf40f203380f3
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 15211988407
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd00c403d0000c00f000c3d
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcffefffbc3333fbcfe30fbc3e03f83fe
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 14133588407
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f00fc03c03f000000c00f000cc0
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03c80fe30fc33d0cc403d30f4f3d
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 14136788487
noncomputable def c1161tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb2781159447c9e0456510ab78115944000a045651007781159447ade0456511eb780004202c9e000108007780004200000000040000280004082ade0001081f278000420
noncomputable def c1161tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11ac5a540038008abd00011ac4a04000000869500008ac5a55f27d63594400000008a05eb7d63594401df58d6510ab7d6359442c9f58d651000022b1281
noncomputable def c1161tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761485636) c1161tlll c1161tllr
noncomputable def c1161tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24f5a2b1abd01648ac6af4ef5a2b1abd000e8ac6af4055a2b1abd5bd68ac6af4ef90008abd5be40022af64f58008abd3bd60022af56f58008abd01640022af64f90008abd
noncomputable def c1161tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93e51ac6af4000010d38201651ac6af4ef946b1abd5be51ac6af4ef5c6b1abd5bd71ac6af4003c6b1abd5be48ac6af64f922b1abd01571ac6af64f5c6b1abd
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028949482173) c1161tlrl c1161tlrr
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951267005) c1161tll c1161tlr
noncomputable def c1161trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eb7d6358ae2c9f58d62b8077d6358ae7c9e04562b8002d6358ae2adf58d62b8ab781158ae7ade04562b800281158ae00000456278000563589e01de04562b8b2781158ae
noncomputable def c1161trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c9f58d5729f27d6355ca01df58d5728ab7d6355ca7adf58d5728b2781155ca7c9e0455728ab781155ca000a045572807781155ca7ade0455728002d6355ca
noncomputable def c1161trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140997376174) c1161trll c1161trlr
noncomputable def c1161trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef5a2b17d75bd68ac5f5e4f900087d73be40021f5d6f900087d701568ac5f5d6f580087d793d60021f5c05580087d7000e8ac5edc003c6b17b73bd60021f5c05900087d7
noncomputable def c1161trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5be51ac5f5e4f946b17d793d71ac5f5c05946b17d73be51ac5f5c055c6b17d73bd71ac5f5d6f922b17d701648ac5f5cef922b17d793e48ac5f5d6f5c6b17d7
noncomputable def c1161trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539838445527) c1161trrl c1161trrr
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939558839) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90362754) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a81158d628ac40040000), (unpackWindows 16 3 5 0x93e4b7c8ef900b27c9e593deb7956f01df27ad6f59deb0156001c0028000), c1161t⟩
theorem c1161tlll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlll.values = true := by
  decide +kernel
theorem c1161tllr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tllr.values = true := by
  decide +kernel
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761485636) c1161tlll c1161tllr (by decide +kernel) c1161tlll_closed c1161tllr_closed
theorem c1161tlrl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlrl.values = true := by
  decide +kernel
theorem c1161tlrr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlrr.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028949482173) c1161tlrl c1161tlrr (by decide +kernel) c1161tlrl_closed c1161tlrr_closed
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951267005) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trll.values = true := by
  decide +kernel
theorem c1161trlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trlr.values = true := by
  decide +kernel
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140997376174) c1161trll c1161trlr (by decide +kernel) c1161trll_closed c1161trlr_closed
theorem c1161trrl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trrl.values = true := by
  decide +kernel
theorem c1161trrr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trrr.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539838445527) c1161trrl c1161trrr (by decide +kernel) c1161trrl_closed c1161trrr_closed
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939558839) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90362754) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 14136788667
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c43f100f4cfc0000c00f000ffc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3fefff80fe3ff40f2f0fbcfe
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 14136788687
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x281159c4000b55d6710b37d5759ac7cde04566b0077d5759ac7cdf55d66b1f37800042001de04566b007780004200000000040000280004082cde0001080b3781159ac
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef9a2ababd9be68aaeaf4003a2ababd3be60022af66f98008abd01668aaeaf40002eab695000e0022af4000000869500008ac4a040002eb128100008aada540598008abd
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d5755ce01df55d5738b3781155ce000a045573807781155ce7cde0455738000556d3820000045627a6f9aeababd0166baaeaf4ef9aeababd00000434e08000557589e
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef9aeab7d79be6baadf5e6f9a2ab7d701668aadf5cef9a2ab7d70166baadf5c05980087d73be60021f5c003a2ab7b77cdf55d573800380087b7000ebaadede6f980087d7
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770902021582) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988461757) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba81155d568aac0040000), (unpackWindows 9 3 5 0x4df33be602cdf37966f01de001c0028000), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770902021582) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988461757) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 14335188407
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f203f83c300c403d0000c00f000c3d
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 14527188407
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03f00f3003000000c00f000f00
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3c330fc0f200f4c3d3cf40fe
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 14591188407
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03f03fc03c03f000000c00f000cc0
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03f83c330fcf3d00f4c3d0cf40f2
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 14655188407
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7fc000c403d3c03f000000c00f003cc0
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3c33f0cc3f03f80c30cc80f20cf8cc3
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 14719188407
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df303fc000c4f000000c00f003f00
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3c330fc0033cf40f203f8303
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 14911188407
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f330fc0fe3ff40f20ff803d30f7c000000c0000c4cfd
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 15167188407
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f00fc03c03f000000c00f000cc0
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0fe0fccc3f0cf4f3d0cc403d30f40f2
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 15359188407
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f203f83f300c403d0000c00f000c3d
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 16459988407
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cb0fdf0f40fd00cb03df0c403d00c40003003c00c0c4c3d
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff30ccccef338c3f033800ec038ff20fcb3f2ffcb0ce
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 15381588467
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0c0fc003d3c0f400f200c300031000003000fc000f031
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 15381588667
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f031000f7f33c000c4f03100cf0333c000003000fc000f33c
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fcf0cefc338303f3c3cbf0f2fc0f400f20c3c830ce
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 15579988407
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd2601370f8003804dc3e3d2601370f80003710382a4de0009ab4000010d382000026e207807780005a1a4de00016240000008695000a000102000000001003bd600004026f5800010000000008a0407780026ad
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbdee26e290c07b89b8a433dee26e290c00380087b73d260009edef4980027b7000e26e290cf7a004d9e2bdeedc42f4807a004d9e201eedc42f48f7a09b884ebde826e2138003b710bd23deedc42f4af7a004d9e2
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32759318606) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x9b8009a00200010000), (unpackWindows 12 3 5 0xbdee7bdc07bdef43de803d2f499e93a4de03bc0038000), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32759318606) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 15643988407
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe0136cf800036d0382000026da07ab2780026ad01de0009ab652780026ad00000434e080000008695949e0001626b278000589000a000102000000001003bd600004024f5800010000000008a0407780005a1
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5a804d95b3caa013656e55a804d95b000e26da50eb5900027b7000e0021edc079004d95b3ca40009ede55a89b6acaad6a26dab2807909b6aca95640136cfab59004db3e3caa26dab2a55900027b7
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1041798323006) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x9b6009a00200010000), (unpackWindows 12 3 5 0xad6b2ad4f2ad6b295647948079564f949e03bc0038000), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1041798323006) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 15835988407
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c4f331ff30000313c0c7fc00fcc03f0000000030000f003f0c0
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3f0c3383cce0cc0c0c32003c8fc3d3c0f40c3d3ccf4030e
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 16219988407
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x434e0800042d038201de000168407780026adacde0009ab40000002281acde00016266f5800010000000000400ef58000100000a00010200000008695
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3ae21684e01ea26e213807ada1684eaceb685a13807ae21684e000e01370f8f59804dc3e0001685a078000621681e000026e207a759804dc3e
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57738114) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ea013678ab3a804d9e2aceb0b4276807ab7109daaceadc42768f59b710b569d66dc42d5a759c2d0b56000f0b42d58f59c2d0b56000edc42d5807ac2d09da
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf5989b8ac39d6626e2b0cf59e216ac39d67885ab0c00389b8ac33d67685ab0e759da16ac39d660009edc00380087b7000f685ab0c003e216ac3
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054817134519) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970651166798) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x9b8c42d6859b8842d0009a00200010000), (unpackWindows 8 3 5 0xacea03d67599eb3acde03bc0038000), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57738114) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054817134519) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970651166798) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 16283988407
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x52903820000db40e0a73780026ad01de000168407780026ad00000434e0800000022819cde00016266f5800010000000000400ef58000100000a00010200000008695
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e76a52938f39da94a4e3ce74a5293a739d294a4e000f6a5293a739804db3e000f4a52938003804db3e00016a5207800009b681e3ce60136cf8079d294a4e
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86591518) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3da949c3000e26da70c00380087b73ce60009ede73980027b7000f4a5270c07989b6a4e3ce626da938f39b6d4a4e000edb52938079b6d4a4e9ce6db5293a73989b6a4e
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e6013676e739804d9db9ce6db5274cf3989b69d39ce626da74e739da949d301e6db5274c079da949d33ce74a5274e739d2949d33ce76a5274cf39b6d49d3
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32701499859) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695589612110) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x136cdb52d4a5294009a00200010000), (unpackWindows 7 3 5 0x139ccf3980f39cde03bc0038000), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86591518) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32701499859) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695589612110) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 16475988407
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd000f4f03d3ccf40031000003000fc000f031
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0cccc303f0c3fc30ce003c803f200c383cce
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 15391188427
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc033f003c8003d3c0f430ce3c0c4f00c000c4300000003c000fc00030f1
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 15391188447
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c4003d0c3c4f031fc0c4f0f1000c4f00cfc0333000000003000fc003c031
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f00cfc303ffc0fc333f3c33bf0f20c33800f23c0f7f03d3c3cbf0ce
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 15391188527
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c338303f3c0f430f1000f400f2000c4300c3c033f00000000300000030f031
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 15391188587
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc00f2000f4f03d0c33800313c0c7f0000000030003c03030f1
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 15391188627
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc00f2000f4f03d0c33800313c0c7f0000000030003c0f030f1
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 15391188647
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c4f031fc0c430f13c0f3f03c000003000fc0000031
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfc303f00cfc333f0c338f0ce3c0f7f03d003cbf0ce
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 15391188727
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc3cff3f0fc00ff3f3fc3c0f00fc00ff03f0000000030000cf0030fc
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0c0fc033f033c80f3d003c830ce000f4f3f13ffc40f31000c4f0310c3c4f03d
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 15391188767
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc00f2000f4f03d0c33800313c0c7f0000000030003c0f030f1
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 15391188787
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc30ff0c338f03d003c8303f0c3c400313c0c7f0000000030003c0f0003d
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 16491988407
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c8c3df0f4cfd00c7c310000c00f00003d
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcffefffbc3333fbcfe30fbc3e03f83fe
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 15413588467
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27e594000289f9430000ac7e50c000009fba1c00000000400f358000100000a000102000031fba1c
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfca1e540003f2c28100000021e54f35c58fb643cd60145960f35c5916583cd6013ed900000002281
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52401744) c1191tll c1191tlr
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xefca26fc00a458fcee000e00226fc003c58fdce9aecc8b22f8003804fdce0028013f3ba6bb00028be0000043ce08000650f38201e628b1eb407989f95a101e6c7e568407980027ad01e6c8b1eb66bb0a2c8be
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614909345) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x63f227e62c880518b1e013d9160a2c7e5000200010000), (unpackWindows 4 3 5 0x1e679ac0038000), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52401744) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614909345) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
