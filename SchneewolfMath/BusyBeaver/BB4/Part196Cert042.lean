import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2935M : Machine 4 := unpackMachine4 14853447277
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0f100cbc3100c300cf0300f1
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fcccecfc8ff2ffcbcce
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 14859847277
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8032c0c80f100c3c0cf0c70f1
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fccce3fcbff2c03bcce
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 14875847277
noncomputable def c2937tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea59ce76407a80b39d901eb684e764000000328100000000600077800050c51d20000a05eda80059d9
noncomputable def c2937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x109da07800043103823bd402da078000006538201eb39ce76407aced09e13bd40000e080004ed0382
noncomputable def c2937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32953022937) c2937tll c2937tlr
noncomputable def c2937trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe59ced58ef680b3b56000f684ed58077967683600016862079ea38005b2601de5b41aa8003ced0c3e
noncomputable def c2937trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf6862b0c003c276ac3000f39dab0cef680b6ac3000f39ced59ea38000483000e000de5c0039676ac3
noncomputable def c2937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009204054) c2937trl c2937trr
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82274334) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d0c4e7684ec59d805b4e7384e659ced0980b39da000140018000), (unpackWindows 6 3 5 0x779ded3bd4f51c0038000), c2937t⟩
theorem c2937tll_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tll.values = true := by
  decide +kernel
theorem c2937tlr_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tlr.values = true := by
  decide +kernel
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32953022937) c2937tll c2937tlr (by decide +kernel) c2937tll_closed c2937tlr_closed
theorem c2937trl_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937trl.values = true := by
  decide +kernel
theorem c2937trr_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937trr.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009204054) c2937trl c2937trr (by decide +kernel) c2937trl_closed c2937trr_closed
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82274334) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 14885447277
noncomputable def c2938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff33f8ff2ffcbcfe0fcb0f1c0cbc3100c3c0c03c73f2
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2938t⟩
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  decide +kernel
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 14891847277
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cbc320fc80f100c3c0cf0c70f1
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcfeffcbc3e33f8c33
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 14914247277
noncomputable def c2940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ccff2ffcbc330fcb032f0c80f100c3c0cc3c73f2
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2940t⟩
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  decide +kernel
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 14978247277
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc333fcbff2f0cf0320fc80f100c3c0cc3c73f2
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 15109447277
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccffffcb3f23fc800ec0c80f1c3c40cc00c3c0cc3303f2
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 15115847277
noncomputable def c2943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333ffff2cfc8ff2003b032c3c4032c330030f0300cc03c43f2
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2943t⟩
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  decide +kernel
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 15119047277
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f13c33030cccc333f0cc30333c0f03c03300f0000c000f0303c3c0cc
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcb0ff230fc803f2c0fcbc3f2fcfc733f13cfc7c3f1c0fc4c3f10cfc7c032
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3b3fce33f380fcec3f3bcfce3003bfff2c003b3ff2f3fc83ff23ffcbc00e
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff0cffcc3fff0fff33ff00ffc30ffcc3ff0033fff380033cc0cf03ff
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 15125447277
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330330c3ff000ef00c803f20cf3bc0cc003c4f00c000c3c03003c30f0f1
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 15131847277
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333ffff2cfc8ff2003b032c3c4032c330030f0300cc03c43f2
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 15147847277
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f1c3c7032c330ccc00c3c0c0333ccc
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fc03ecfc8ff2ffcb03e
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 15151047277
noncomputable def c2948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccffffcb3f23fc803ec0c80f1c3c40cc00c3c0cc3303f2
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2948t⟩
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  decide +kernel
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 15160647277
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccffffcb3f23fc803ec0c80f1c3c40cc00c3c0cc3303f2
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 15170255277
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcff20fcb3f2ffc803203370cd03c40300033c0cc3c7032
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 15170263277
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c3c30f0330f1
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff230ccc3f0fcb3f2c0c80f2c3c8ff2
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 15170279277
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc03f33ffff2cfc8ff230cf03203370cd03c403030c3c0cc3c43f2
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 15170295277
noncomputable def c2953tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc30030cc0c33c30c3c3c0fcf0000c0f0303ccc0f00c
noncomputable def c2953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd0c33730cd0f33700f1c3c33cf0c003c7c0cd
noncomputable def c2953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c2953tll c2953tlr
noncomputable def c2953trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcb0cf2f33c803f2c03cbc0f2ccf37c032003c80cf2
noncomputable def c2953trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cff0c3ff30ff0f3fc333fcc0cc303fcc0ff333f
noncomputable def c2953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2953trl c2953trr
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 6 3 2 0x3f30fcc00), c2953t⟩
theorem c2953tll_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tll.values = true := by
  decide +kernel
theorem c2953tlr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tlr.values = true := by
  decide +kernel
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c2953tll c2953tlr (by decide +kernel) c2953tll_closed c2953tlr_closed
theorem c2953trl_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953trl.values = true := by
  decide +kernel
theorem c2953trr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953trr.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2953trl c2953trr (by decide +kernel) c2953trl_closed c2953trr_closed
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 15170319277
noncomputable def c2954tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3556be7ed3c01e2f9fb4935568136d3cd55a39fb4f0078800050c0000000060355e8000180d55a00014300788e7ed24
noncomputable def c2954tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca05baccfcf9f88eb33f3e7e23aca6cf9f88eb2000e7e000ca6cf9f86eb29b3e7e000ccfcf9f8
noncomputable def c2954tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1901731002872) c2954tlll c2954tllr
noncomputable def c2954tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2add0073f658eab3f3fcd4003a6cff45000f3f3fd163aaa6cff35ab540026c74f150009b1d6eaa9b3fcd5baacfcff35
noncomputable def c2954tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8eaa000fdd4f1d79f3f656eaa000fdd400079f3f65000167cfd96add59f3f653c7567cfd96add79f3f65
noncomputable def c2954tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038577254245) c2954tlrl c2954tlrr
noncomputable def c2954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83661441) c2954tll c2954tlr
noncomputable def c2954trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2add79f3afa3c7401cebeaadd59f3afa3c7567cebeaadd0009ada3c540000e0800000653820001e494e0aadd0073afa
noncomputable def c2954trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6eaa0003a9c00059fec9f0001e7fb27c00380038976a8e000120e2a380004830000f9f920c003cfc9897
noncomputable def c2954trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038704655098) c2954trll c2954trlr
noncomputable def c2954trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab7401fb35dbaacfcf6cf8eab3f3db3dbaaa6cf6cf01e204d9eadbaa80036cf8eaa000db3e3aaa6cf6cf
noncomputable def c2954trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2f9f9fac0788e7e7ebd55af9f9facf1d79fecd7ab7567fb35cf1d59fecd7ab75e7fb35f5568e7e7eb
noncomputable def c2954trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038577298647) c2954trrl c2954trrr
noncomputable def c2954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3665353205675) c2954trl c2954trr
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943394775938) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7cfc39f809b79f3b3e601ce7e7a6cf9f9200240018000), (unpackWindows 10 3 5 0xf1d55ba8eaadd54078eaad3c5556a80038000), c2954t⟩
theorem c2954tlll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlll.values = true := by
  decide +kernel
theorem c2954tllr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tllr.values = true := by
  decide +kernel
theorem c2954tll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1901731002872) c2954tlll c2954tllr (by decide +kernel) c2954tlll_closed c2954tllr_closed
theorem c2954tlrl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlrl.values = true := by
  decide +kernel
theorem c2954tlrr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlrr.values = true := by
  decide +kernel
theorem c2954tlr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038577254245) c2954tlrl c2954tlrr (by decide +kernel) c2954tlrl_closed c2954tlrr_closed
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83661441) c2954tll c2954tlr (by decide +kernel) c2954tll_closed c2954tlr_closed
theorem c2954trll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trll.values = true := by
  decide +kernel
theorem c2954trlr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trlr.values = true := by
  decide +kernel
theorem c2954trl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038704655098) c2954trll c2954trlr (by decide +kernel) c2954trll_closed c2954trlr_closed
theorem c2954trrl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trrl.values = true := by
  decide +kernel
theorem c2954trrr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trrr.values = true := by
  decide +kernel
theorem c2954trr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038577298647) c2954trrl c2954trrr (by decide +kernel) c2954trrl_closed c2954trrr_closed
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3665353205675) c2954trl c2954trr (by decide +kernel) c2954trl_closed c2954trr_closed
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943394775938) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 15170335277
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff2c3f70f103f7c0c00c0c0c03c7032
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 15170359277
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c3c30f0330f1
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffff20fcb3f23fc8c33
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 15170391277
noncomputable def c2957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c33c0c80fdc3f40f100c3c0cc3c43f2
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2957t⟩
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  decide +kernel
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 15237447277
noncomputable def c2958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fc0ce3fcbff2c3383f200cb03203c40300033c0cc3c73f2
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2958t⟩
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  decide +kernel
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 15243847277
noncomputable def c2959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fc0ceffc800ec33b3f2c0c83f2c3c4030f0300f100c8ff2
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2959t⟩
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  decide +kernel
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 15259847277
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e7381e000149ce078000527038200010a40e08ef5000981e3bd40000e08000006538200000000600077800050c0000000ca040004e70382
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c2939c3000f385270cef680099c3000f39ce70c003d2739c3000e99c28f9ea380004830001385207807781306aa01de04ce0d80038003797
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69810206) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e14852749ce73981334ce000240018000), (unpackWindows 4 3 5 0x1de77a80038000), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69810206) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 15269447277
noncomputable def c2961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff03f8ff2ffcb0fe0fcb0f1c0cbc0c00c0c0c03c73f2
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2961t⟩
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  decide +kernel
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 15275847277
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c703200c3c0c03c7c32
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fccfef0f80fec3fbcfe
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 15291847277
noncomputable def c2963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc3fbff203f8c33cfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2963t⟩
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  decide +kernel
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 15295047277
noncomputable def c2964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fb03e03f8ff20fcb3f2ffcb0f1ff300f1f330030f030ccc3f33032
noncomputable def c2964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffffcccff0fff3f3f3cc3f330cf3fe3ffbffe33ccff3
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2964t⟩
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  decide +kernel
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 15298247277
noncomputable def c2965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccff30ccff2ffc80ff0fcb0f1c0cbc0c00c0c0c03c73f2
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2965t⟩
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  decide +kernel
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 14146247297
noncomputable def c2966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcff2ffcb003c3c43f200c3c0c03c73f2
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2966t⟩
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  decide +kernel
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 14210255297
noncomputable def c2967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0f13337ccdf03003100c3c30c0300f1
noncomputable def c2967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00cc3f33ffff20fcb3f23fc8003
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2967t⟩
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tl.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tr.values = true := by
  decide +kernel
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 14210295297
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3430cdc03c70031003c7c0f1c0c33f00c00c30f030000c300303c033c30c
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fffc3ff303f0030f00c30c3fcf3f2fcfcb03f2f03c803f2f0fcbc003
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 14210375297
noncomputable def c2969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfdff3003103c43cccf30c0c00c3c30f030fcc
noncomputable def c2969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fc0ffc3fcff2ffc83f203cb0f2cfcb003
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2969t⟩
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tl.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tr.values = true := by
  decide +kernel
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 14274247297
noncomputable def c2970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc00cff2ffc8c030fc8032c0c80f100c3c0cc3c73f2
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2970t⟩
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  decide +kernel
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 14338247297
noncomputable def c2971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffffc8003c00c3f2cfc80f100c3c0cc3c4ff2
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2971t⟩
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  decide +kernel
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 14466263297
noncomputable def c2972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df03003100c0c30f0c00f1
noncomputable def c2972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff2c00cc3f0fcb3f2f3340f2c3c8ff2
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2972t⟩
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tl.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tr.values = true := by
  decide +kernel
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 14466279297
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc337c0c00c0c30f0c00f1
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffff20fcb3f23fcb003
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 14466295297
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc33c0c0c30f0c0cc0f3000c0c30f0c3f30
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffcc0c0c3c30c3f20334ccdf337003
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 14466303297
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d0c334f30c030c400f13ccc0f00c000c0f0303f0c0fc0c
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3ffccc30c0fc3c3ff300fc303003c803f2f000fc0c3
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 14466319297
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f00c3f030fc30000c0f030030c030f0
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ffcf0300cffcc0300f3403f2f000c0f03
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 14466335297
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00ccff33f7cfd0fcbc0c03c7c3000c0c3030300fd
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 14466359297
noncomputable def c2978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ff003f3f43f230fc0f103f7c3000c0c30f030cfd
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2978t⟩
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  decide +kernel
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 14466375297
noncomputable def c2979tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1df76ddaa1ea8ddb76a88aa346ddaa0077d1b76a87aa346ddaa0128d1b76a88aa20051aa007780086a87aa20051aa000021b791c00000000600077800050c000176de47012880146a8
noncomputable def c2979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x128ddb7534000146ddb21ea8ddb753404a346dd4d0077ddb75348aa376dd4d0077d1b75347aa346dd4d1ea8801453404a376ddaa012880085348aa200514d22a8d1b7534
noncomputable def c2979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381791852200) c2979tll c2979tlr
noncomputable def c2979trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x936edbc500000194e0951536edbc500240a36f14ef536edbc59454dbb6f14ef5028dbc554540a36f14003810dbbd0000000ca0400036ed281000edbb6ef6515028dbc5
noncomputable def c2979trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x251536ed8df0024dbb637cef536ed8df54540a3637e515028d8df5454dbb637d5150000a530024043637c003b6ed7973bd4000100c00380037979454000288cef5028d8df
noncomputable def c2979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98194306) c2979trl c2979trr
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98268872) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5db7a36e0051b76828d021a00200018000), (unpackWindows 10 3 5 0x902518aa2f544077ca2a545477a80038000), c2979t⟩
theorem c2979tll_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tll.values = true := by
  decide +kernel
theorem c2979tlr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tlr.values = true := by
  decide +kernel
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381791852200) c2979tll c2979tlr (by decide +kernel) c2979tll_closed c2979tlr_closed
theorem c2979trl_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979trl.values = true := by
  decide +kernel
theorem c2979trr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979trr.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98194306) c2979trl c2979trr (by decide +kernel) c2979trl_closed c2979trr_closed
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98268872) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 14466399297
noncomputable def c2980tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd003c40cf10c3300f0c3fc303ccccffc0ff30ccfc0f030000c3303003cc0f00c
noncomputable def c2980tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0c3fc3cff300ffcfc30ff0ccf3f0cf0c03c3f0f0c03f20f3f4cffdf000c0fc3
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2980t⟩
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980tl.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980tr.values = true := by
  decide +kernel
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 14565447297
noncomputable def c2981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00ccff03f8cfef3fbc3103c7c0c00c0c0c30c43f2
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2981t⟩
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  decide +kernel
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 14603847297
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c32f0c83f2c3c403200c3c0c03c7032
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f00ccff303bc0effc800ec03b003
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 14607047297
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fcc0ef03b00330cbc3200c3c0c03c43f2
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 14613447297
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230cbc0c00c000c30300f1
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc03f00c0030038c0ef03b003
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 14619847297
noncomputable def c2985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ccffc00cc0ef038c030fc8c32f0c80f100c3c0c00c800e
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2985t⟩
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  decide +kernel
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 14635847297
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fcc3ef0fb00330cbc3200c3c0c03c43f2
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 14639047297
noncomputable def c2987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fcc3ef0fb00330cbc3200c3c0c03c43f2
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2987t⟩
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  decide +kernel
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 14655047297
noncomputable def c2988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00fc3ec00c0ff0fc8c32f0cbc0c00c0c0c03c4c3e
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2988t⟩
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  decide +kernel
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 14658295297
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd03c4f0cfc300cdf030f30fcc3c3000c0c300cc030c
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff00fc0c3c30cc3f3c0c303cc0cc03000f003f00ff03
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 14658303297
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccd003c8030d030c400f10c334f00c3f030fc30000c0f0303ccc0f30c
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cfff330c303f0f0ffc3033cc0fcc03f000cf0033f00fc0c3
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 14658375297
noncomputable def c2991tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78e2fb6a88aa7b6edaa26a9edbb6a80527b6edaa000022fba1c00000000600078800050c0001b6ee870078edbb6a8
noncomputable def c2991tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a9e2fb5340527b6ed4d0078e2fb5348aa78bed4d22a9edbb5349aa78bedaa0149e2fb6a801e3b6ed4d26a9edbb534
noncomputable def c2991tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382065809064) c2991tlll c2991tllr
noncomputable def c2991tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a9801855c00018bedb40149800855c8aa6006157014e8018bb801fa0022ee22ae8018bb89aba0062ee00006dbb6d0
noncomputable def c2991tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x28ddb7735535376ddcda4d4ddb7734003df6ddc50000ddb4a040005f6d281000eddb7714f15376ddcd
noncomputable def c2991tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2991tlrl c2991tlrr
noncomputable def c2991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88553272628) c2991tll c2991tlr
noncomputable def c2991trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6538254d40c5f7d69350317df500280c5f7d40038117df554d57db77369355f6ddcd00297db7734f150317df5
noncomputable def c2991trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa60061cac078800872b8aa60061cac003df6d8973c54000100c0038003897000eddb625e9350000c23
noncomputable def c2991trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114971522) c2991trll c2991trlr
noncomputable def c2991trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2935376d9ef54d4000318cf15376d9ef54d4ddb67be935030eecf000e043bb1cf15030eecf54d40c3bb3c00a030eecf
noncomputable def c2991trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4d40c5e7bcf1503179ef54d40c5e7bc00a5f6d9ef3c557db67bd5355f6d9efa4d57db67bc00a01179ef
noncomputable def c2991trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2742475247) c2991trrl c2991trrr
noncomputable def c2991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88449582891) c2991trl c2991trr
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036529360333) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x317dedbb00300c5c08bdf6d6eda00200018000), (unpackWindows 10 3 5 0xa02939aa7154c078d26a54d478a80038000), c2991t⟩
theorem c2991tlll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlll.values = true := by
  decide +kernel
theorem c2991tllr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tllr.values = true := by
  decide +kernel
theorem c2991tll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382065809064) c2991tlll c2991tllr (by decide +kernel) c2991tlll_closed c2991tllr_closed
theorem c2991tlrl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlrl.values = true := by
  decide +kernel
theorem c2991tlrr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlrr.values = true := by
  decide +kernel
theorem c2991tlr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2991tlrl c2991tlrr (by decide +kernel) c2991tlrl_closed c2991tlrr_closed
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88553272628) c2991tll c2991tlr (by decide +kernel) c2991tll_closed c2991tlr_closed
theorem c2991trll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trll.values = true := by
  decide +kernel
theorem c2991trlr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trlr.values = true := by
  decide +kernel
theorem c2991trl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114971522) c2991trll c2991trlr (by decide +kernel) c2991trll_closed c2991trlr_closed
theorem c2991trrl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trrl.values = true := by
  decide +kernel
theorem c2991trrr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trrr.values = true := by
  decide +kernel
theorem c2991trr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2742475247) c2991trrl c2991trrr (by decide +kernel) c2991trrl_closed c2991trrr_closed
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88449582891) c2991trl c2991trr (by decide +kernel) c2991trl_closed c2991trr_closed
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036529360333) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 14786295297
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7aa346d1aa22a8d1b46a804a201d1aa1ea880746a88aa201d1aa0077d1b46a8000146da471ea8800050c8aa200014322a4800018000000000601ea4800018001de000143007780746a8
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef50003a255454000e894000000328104a346d14d000051b46c80000da34a04077d1b45347aa346d14d22a8807453401de01d14d1ea8807453404a201d14d22a8d1b4534
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79676786344) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd4000120d515000048300000194e0a515368da450024da3691400051a53823bd4da369165150e8da4500243a36914ef50e8da45000e3a36cf4003b68db3d54543a36915515368da45
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x90e8d8db0024da3636d515368d8d394543a3634cef5368d8d39454da3634e51500038d33bd43a3634cef500038d3000e3a35e5c003b68d7975454000e34d5150e8d8d3
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538327) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548257798693) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x28da00746d1a3a340018000), (unpackWindows 10 3 5 0x902518aa2f544077ca2a545477a80038000), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79676786344) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538327) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548257798693) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 14786311297
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0cd0ccb33203c70f100c0c30f0300cd
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33cfcf333ffff20fcb3f23fcb033
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 14786375297
noncomputable def c2994tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x128d5b76a87aa356ddaa22a8d5b76a804a201d5aa1ea880756a88aa201d5aa0077d5b76a8000176de4722a8800050c000156de4722a4800018000000000601ea4800018001de000143007780756a8
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55b76c88aa376dd4d0128ddb753401df76dd4d22a8d5b753404a356dd4d1ea8ddb753401df56dd4d22a8807553404a201d54d0128ddb76a87aa376ddaa22a8ddb76a87aa201d54d1ea8d5b7534
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32176305832) c2994tll c2994tlr
noncomputable def c2994trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x936edbc55454dbb6f1651536edbc500243ab6f155150eadbc594543ab6f14ef536edbc5000edbb6ef65150003aa5000e3ab6ef4ef50003aa50000000ca0400036ed2815454000ea94ef50eadbc5
noncomputable def c2994trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x936ed8df5454dbb637e51536ed8df00243ab637d5150ead8df94543ab637cef536ed8df9454000e35c003b6ed7975454000e35d515000048300017694e08ef50000483000e000de5cef50ead8df
noncomputable def c2994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2994trl c2994trr
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98268872) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176deadb80756dda3ab40018000), (unpackWindows 10 3 5 0x902518aa2f544077ca2a545477a80038000), c2994t⟩
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tll.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlr.values = true := by
  decide +kernel
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32176305832) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994trl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trl.values = true := by
  decide +kernel
theorem c2994trr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trr.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2994trl c2994trr (by decide +kernel) c2994trl_closed c2994trr_closed
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98268872) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 14786391297
noncomputable def c2995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fcb033c3f70f103f7c0c00c0c3003c43f2
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2995t⟩
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  decide +kernel
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 14853447297
noncomputable def c2996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03333ff0ceffc80ce00cf3f2c3c43f230c40300033c0c03c4ff2
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2996t⟩
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  decide +kernel
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 14859847297
noncomputable def c2997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80320fcb3f2f0c40f100c3c0c30c70f1
noncomputable def c2997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03330cccffc338cce003b00e033bcce
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2997t⟩
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  decide +kernel
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 14885447297
noncomputable def c2998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc0cccff03f8ff2ffcb0fe0fc80f1c3c7c0c00c0c0c30c73f2
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2998t⟩
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  decide +kernel
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 14891847297
noncomputable def c2999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbc320fcb3f2f0c40f100c3c0c30c70f1
noncomputable def c2999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff033f0cccffc3f8cfe30fbc3e03fbcfe
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2999t⟩
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tl.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tr.values = true := by
  decide +kernel
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 14907847297
noncomputable def c3000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc3fbff203fb033cfcb0f10fc8c3100c3c0c03c4ff2
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3000t⟩
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  decide +kernel
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 14914247297
noncomputable def c3001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0ccff2ffcbc330fc8c32f0c80f100c3c0cc3c73f2
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3001t⟩
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  decide +kernel
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 14978247297
noncomputable def c3002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc33ffcb033f0cc3f2cfc80f100c3c0cc3c4ff2
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3002t⟩
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  decide +kernel
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 15106255297
noncomputable def c3003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30333c0cc00033000c3c03300f03c3c33030000c03030003c3f0f0
noncomputable def c3003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033433cd0033700cd3033703f130fc700f1fc33000f100fc7c3f1
noncomputable def c3003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c3003tll c3003tlr
noncomputable def c3003trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcb3ff2c3fc8cff2f3fc8c3f2f0fc803f23cf37f3cdc0fc80ff2
noncomputable def c3003trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcfff30ff0cfff33ffc00ffc03ffffc80033f00cc30ff
noncomputable def c3003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c3003trl c3003trr
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3003t⟩
theorem c3003tll_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tll.values = true := by
  decide +kernel
theorem c3003tlr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tlr.values = true := by
  decide +kernel
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c3003tll c3003tlr (by decide +kernel) c3003tll_closed c3003tlr_closed
theorem c3003trl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trl.values = true := by
  decide +kernel
theorem c3003trr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trr.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c3003trl c3003trr (by decide +kernel) c3003trl_closed c3003trr_closed
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 15106263297
noncomputable def c3004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd033400dc0370cd03c7c0c00c4cf000c3c30f3c30f1
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff0333fcbff230ff0f20fcbfcdcf34fcd03cb3f2
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3004t⟩
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tl.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 15106279297
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370f10f373cd3033c0c00c0cf0f3c00f1
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33ffff20fcb3f23fcb033
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 15106295297
noncomputable def c3006tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7aaa01c5aa2aaa80716a801de0025aa1eaa80096a8aaaa0025aa2aaa800050c000096da470077800050c00000000602aaa80001807aaa000143000059b691c
noncomputable def c3006tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aaaa5b66a801df16d9aa2aaa80766a801de96d9aa1eaaa5b66a87aab66c5aa2aaad9b16a8aaaa96c5aa1eaac5b16a8aaab16c5aa1eaa80766a8
noncomputable def c3006tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107392071336) c3006tlll c3006tllr
noncomputable def c3006tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77a5b15347aaa96c54d007780715347aaa01c54d2aaa8071534aaab66d9aa1eaa8009534aaab16d9aa0077d9b66a87aab66d9aa2aaa8009534
noncomputable def c3006tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aaaa5b65347aab16d94d1eaa8076534aaaa01d94d1eaaa5b653401df66c54d1eaad9b153401df16c54d1eaac5b1534aaab16c54d2aaad9b1534
noncomputable def c3006tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932025791796) c3006tlrl c3006tlrr
noncomputable def c3006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107425646248) c3006tll c3006tlr
noncomputable def c3006trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x555404b6d54ef50e2db55000edb36cf55550003b553bd404b6d5400000032810000d8b4a0400025b16c87aab66d94d2aaad9b6534000166c5b20003812db3d
noncomputable def c3006trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15550000483000e000de5c000006538200011694e08ef5000048355543b36d54ef536cdb553bd4d8b6d55555362db553bd43b36d5555536cdb55
noncomputable def c3006trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465940892501) c3006trll c3006trlr
noncomputable def c3006trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1555362dac73bd43b36b1cef50e2dac7555438b6b1cef5362dac75554000eb1cef5012dac7000ed8b5e5d5550000aa73bd4000eb1d555012dac7
noncomputable def c3006trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x155536cd8db0024db3636d555362d8db55543b3636c0090ecd8db555404b636c009012d8db3bd4db36b1d55536cdac75554000e36d5550e2d8db
noncomputable def c3006trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465941547719) c3006trrl c3006trrr
noncomputable def c3006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954390423) c3006trl c3006trr
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932059366708) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb36d16d92db0076b36316c52d880716d9a3b35b168e2d025a00240018000), (unpackWindows 7 3 5 0x15555eaa80ef555477a80038000), c3006t⟩
theorem c3006tlll_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tlll.values = true := by
  decide +kernel
theorem c3006tllr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tllr.values = true := by
  decide +kernel
theorem c3006tll_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107392071336) c3006tlll c3006tllr (by decide +kernel) c3006tlll_closed c3006tllr_closed
theorem c3006tlrl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tlrl.values = true := by
  decide +kernel
theorem c3006tlrr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tlrr.values = true := by
  decide +kernel
theorem c3006tlr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932025791796) c3006tlrl c3006tlrr (by decide +kernel) c3006tlrl_closed c3006tlrr_closed
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107425646248) c3006tll c3006tlr (by decide +kernel) c3006tll_closed c3006tlr_closed
theorem c3006trll_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trll.values = true := by
  decide +kernel
theorem c3006trlr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trlr.values = true := by
  decide +kernel
theorem c3006trl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465940892501) c3006trll c3006trlr (by decide +kernel) c3006trll_closed c3006trlr_closed
theorem c3006trrl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trrl.values = true := by
  decide +kernel
theorem c3006trrr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trrr.values = true := by
  decide +kernel
theorem c3006trr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465941547719) c3006trrl c3006trrr (by decide +kernel) c3006trrl_closed c3006trrr_closed
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954390423) c3006trl c3006trr (by decide +kernel) c3006trl_closed c3006trr_closed
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932059366708) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 15106303297
noncomputable def c3007tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0f03f3c0f330000c0f0303f0c0ff30
noncomputable def c3007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3400f100c34ff0c3c030fc0c3cc300c31
noncomputable def c3007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3007tll c3007tlr
noncomputable def c3007trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ccfc033f30cc00f20f33433cd0ff3403f2
noncomputable def c3007trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc3c3f0c3ffcff3f03cfccf3f0fcc303f
noncomputable def c3007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c3007trl c3007trr
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3007t⟩
theorem c3007tll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tll.values = true := by
  decide +kernel
theorem c3007tlr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlr.values = true := by
  decide +kernel
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3007tll c3007tlr (by decide +kernel) c3007tll_closed c3007tlr_closed
theorem c3007trl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trl.values = true := by
  decide +kernel
theorem c3007trr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trr.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c3007trl c3007trr (by decide +kernel) c3007trl_closed c3007trr_closed
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
