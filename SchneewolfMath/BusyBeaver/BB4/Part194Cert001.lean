import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c20M : Machine 4 := unpackMachine4 1086735257
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x72351bcd78014d0071c5c753401c717358746f3a34035d1bce8d1cd746f3a34723401c717000046f3a34035d1bcd0b1cd746f342cd61c00010300000000180735c0000600077000040c00011bce87007746f3a34
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ae6de6b745001b79add14ee6de6b74546b0000dd15ae680038b9c39a000e2e69ac0003745000e000dc54ee68000715c39a0001c570e4000028175351bcd780ee400002810000000ca04ee680038b9
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89463404000) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cd74d716a2d61c0015a880d74d716a200000194e09aea5e6b8e9c3a979ae3a407700056a2002979ae3a70ea0e37d4d6b9179ae3a4eea0e37d4d6b9038df53400a0e37d4d6ba838df534eea5e6b8e9
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29ac0e379bbc39a38de6ed1ac0e379bb3b9a38de6ec0038e379bb001a38de6edae68e379bb735d35c5b480774d716d2035d35c5b4b5870071bb6035c01c6ed9cd70071bb6000135c5b4b5874d716d2
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944285110) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3360508262213) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x71bc6f300e379ac0018000), (unpackWindows 20 3 5 0x75340a69c8d535846b18751aea1dd40029ac39cd701ae01dd8735ae69dcd001ad7200038000), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89463404000) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944285110) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3360508262213) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1150735257
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x380038153c1a0002055b0680008150000000ca04f0400002816c100000a079a7000050d002c39e79534d8000040cb734000dd320d80000180000000006034e5000018001e000010339ab0e79e54
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x39a68e79ac3b73401cdae80038e79ac301e001cf2d807800056a2d3600015a8b4d80073cb6d5b801cf5979a6800384d05b801cf594f0680039c1e69c000e6a6dcd4f35b356c1a000e7040000065382
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83057437) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf201cc0018000), (unpackWindows 13 3 5 0x6adc05b96e6b9ab0016d36003c39a7734d6c1a78340038000), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83057437) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1214735257
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ce50000281c5b001c6d5007c46b3b543b940000a07167000050c00000000601cd7000018001dc00014330dc0071b54
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb62c000dd16ce680038b96e2c000dd14003d675c253b9a0001c56ce68000715000e000dc54ee680038b9
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x770071ab600011acea7807700056aac59c0015aa800000653826e1a38d7136d868e35c4d3e2c38d71340004ea9382
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb62c38d66ecf8b0e359bb6e2c38d66ec000567548301f11acdb6b0dc46b36dac5b11acdb680038e359bb
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3394903677622) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1066911620173) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a8e358d6601c40018000), (unpackWindows 15 3 5 0x18b630dc00f8b62cdc58f8b62ce01dd6c35b869f0db39a77340038000), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3394903677622) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1066911620173) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1294735277
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033b0ce3fc83f2cfcbff2f3370f13334c3100c300c03c4032
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 2574735277
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3340323037cf10034ccdc3c4c3103c700c00c303000c4cf1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfff3b3ce3f3800fc33bff2033b3f2c3c83f23fc83ce
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 3854735277
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033b0ce3fc83f2cfcbff2f3370f13334c3100c300c03c4032
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 7694735277
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc334f0cd303c7c0f10c3343031003c4c00c000c30030f003300f1
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0338000f3cfcbf3f20033bc3f20cfcb03f2c00c803f230fcb33f2
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 8974735277
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3cd99ce72e0f363b39cb801d99ce72e0f360339cb83cd997672e00760339cb801d8ece72e0f360019cb801d99cbb2e00760019cb801d80cbb2e0000000018001d800010318b60000cb801d8ecbb2e007665d9cb8
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x672ebd101d80cbaf440003b2ebd13b10003af44003e7398b101e79ce62c400065cebd1000eece62c400383398b101e60ce62c4ec580198b10000000ca040038003615000f97662c4079bb398b1
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1684566704769) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1975e8780003b31a1e00019cc687800065d738200000194e0800039d73823b100016878079e72e65d01e6ecb9974003e72e65d01e60cb9974ec5800e65d000f9739974003832e65d000eecb9974ec40000382
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa672e75f00280cb9d7c00a3b2e75f00299ce5d1c00a3b3974701e8ece5d1c07a673974700280ce5d1ceca001974700299765d1c003e731a4e01d80cc68b8003e5d79b262280001c5c07a0339747
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31677314466) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047718865) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce72ece419ce5d900339cb9d97032ecb9c00380018000), (unpackWindows 6 3 5 0x7980ec3b1676200038000), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1684566704769) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31677314466) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047718865) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 10254735277
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0cec338ff20fcb3f2ffc80323337ccd03c4030c030c31c3c7032
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 14094735277
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033700c00c0c300030c31
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc80cec33b3f2f3340320fc8ff2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 15374735277
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033b0ce3fc83f2cfcbff2f3370f13334c3100c300c03c4032
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 16654735277
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf334032f0c40f100c300c30c70f1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fc0cecfc8ff2ffcb0ce
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 21774735277
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033b0ce3fc83f2cfcbff2f3370f13334c3100c300c03c4032
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 23054735277
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c8ccdf3c4c0df3340f1c3c700c00c303030c4cf1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fffcecf38fce00fc0cec338ff20fcb3f2ffc83ce
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 94735277
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c4c0f1f03303031003c4c00cf003000f0000c30030c03c0c0cc
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf37f3cdfc33433cdccf3430cdcc334c3f100fc703f1f0fc4f0cd
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fcbcff2fcfc80ff2c3fc833f2ccfc8c3f200fcb03f2f0fc8f3f2
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0fc303f000c0303c0c0c00cec033bfff2cffc8fff2c0038c003
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 158735277
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd00c80f100c300c30c70f1
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f0ce3fcbff20338303
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 222735277
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2003cb00f2cc334300d0c33700320c3c400f1c03c4c00c000c0c0300c0c730f1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f3f03c3c0cc30303c0ccf0300c0f03ce30f3b00ce30fc800ce00f3b0303
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 414735277
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x188380002810000000ca04076564a43c002159290f0000564a7c0000f5929ec0076164a43c00000000600076000040c000e5929ec0008164a43c
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x622f5ad6b2608b80b5ac9622e5ad6b2608b96b5ac9622e0016b2608b8005ac9000e000d854003c94f6150001253e07588b80b5ac9
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76870273) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4115acaea8ec416b2baa04105acaea8ec456b2baa3b100016478ec400b2baa3b100000e0800000653820000a794e0810400b2baa
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x215ac948c07616b252300205ac948c07656b25233b115ad657810456b595e041002d6578ec416b595e04105ad657807600b2523
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014686767454) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2236560923337) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad6a5ad405ad6b22d6402ca4a7d64a2c9400140018000), (unpackWindows 6 3 5 0x800ec041076200038000), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76870273) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014686767454) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2236560923337) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 478735277
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe59322e40004648281000e000dc54003c64871501dd58caa81ca3800028100000000600077000050c01dcc8caa800000003281
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7700b262b00012ac64780003232403000158c900cee5000591e3b940000e08000006538200012414e08000499191e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013274809) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11956b19323201652ac64c8964c8c9000140018000), (unpackWindows 4 3 5 0x1dc77280038000), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013274809) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 734735277
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf3340cd03c70f1c3370ccc0300ccf3c003030c0cf00030c31
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf033c3380330ccc00e3fcbff20fc8fcdff34032cfc80ce
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 1054735277
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d94a2d0f00764a8b43c00212a2d0f0003d28b7b000000000600076000040c000e592dec0008164b43c
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x125be0740038003615000f45bd854000000328100012a2df00000528b7c0620e0000a04000516f281
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2234037308) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b112a528b8ec41654a2e041059528b8ec4000591e3b100000e0800000653820000b794e0810400b2a2e
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x214a5168c0084a945a301d94a5168c00816545a33b114a528b81045294a2e01d802c968c0764a945a3
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69871421998) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85391389) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14a5254a1654016545be945ca8b2c9600140018000), (unpackWindows 5 3 5 0x1001d876200038000), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2234037308) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69871421998) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85391389) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1118735277
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca380002810000000ca06d5700b2b34b55c38cacd2d573632b34b55c00014300770e32b2400000000602d57000018001dc00014300773632b24
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d6a964d74575ab1935d14003c64d8b975ab19362e5d6a800374575aa000e2e4003964d8b975aa0001c540038003715000f1925c55d6a964d8b9
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73699969) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeeb49b1acaabad26c6b2aaeb0005aca3bac01c6b2aaeb0071aca3b94001647aae5000591eab940000e08000006538200012494e0800049b191e
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb55cd8c9b6c0770e326dbb55c38c9b6c07736326db0000d8c920c07700b26ababac01c6558eeb49b1956abad26c655ad5700b26ab
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025155471702) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8c871900b2936201c6326964d8c9200140018000), (unpackWindows 9 3 5 0x55d63baceb56d5700eeab9477280038000), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73699969) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025155471702) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1326735277
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2f3c4ccdf3340f1c3c700c00c303030c4cf1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefff8c0fc3f83fe3fcbff203fb3fe
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 2606735277
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334032f037cf1c034ccdc3c4c3103c700c00c3030c0c4cf1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ff8c0fc3fbff203fb3f2f3c83f23fc83fe
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 3886735277
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3f8ff20fcb3f2ffc80323337ccd03c4030c030c31c3c7032
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 7726735277
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3f8ff20fcb3f2ffcbccdc3c4ccd30c4030003300c03c4032
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 9006735277
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333400dc0340f100c300c30c70f1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f8ff200c83f2cfcbff2
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14126735277
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8ff20fcb3f2ffcbccdc3c4ccd30c4030f0c300c03c4032
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 15406735277
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4ccdf337c3100c300c30c40f1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fecfc8ff2ffcb0fe
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 16686735277
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccdf334032f0c40f100c300c30c70f1
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fecfc8ff2ffcb0fe
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 21806735277
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc334c3100c000cc0300f1
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8ff200c83f2cfcbff2
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 23086735277
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0fe3fc83f2cfcbff2f3370f13334c3100c300c03c4032
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 126735277
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2c3c4ccdf3370cc30c700c00c000c03300f1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0c30f0f3c303fb0fe3fcbff200f80c3
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 190735277
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30c40f100c000cc0330f1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3ffc80fe0fcb3f23fcb0fe
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 254735277
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd00c80f100c300c30c70f1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fe3fcbff203f83c3
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 446735277
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000dc54000555191d720e0000a06cc380002810000000ca0400916aa44492245aa911119b000061400000000600077000040c000e5aaa2e248c96aa8d8
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7700b5523466c02d54cf3660005a9e049002d72a912400b5caacd980000e0800000653820491554659512455519653b900000e08ee40005a9e
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2511616367445) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xb52d5400140018000), (unpackWindows 11 3 5 0x1246519b4912002403bb3662248049077200038000), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2511616367445) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 510735277
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe59b22e40004668281000e000dc54003c66871501dd58cea81ca3800028100000000600077000050c01dcc8cea800000003281
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7700b362b00013ac66780003233403000158cd00cee5000599e3b940000e08000006538200013414e080004d9199e
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013405881) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x119d6b19b23301673ac66c8966c8cd000140018000), (unpackWindows 4 3 5 0x1dc77280038000), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013405881) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 766735277
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c4ccdf337ccc30c7c0c00c300c33300f1
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0fec3fbff2cfc8ff2c0f8cf3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 830735277
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd00c80f100c300c30c70f1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe3fcbff203f83f3
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1086735277
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d95aad0f00764eab43c00213aad0f0003d6ab7b000000000600076000040c000e59adec0008166b43c
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135be0740038003615000f55bd854000000328100013aadf0000056ab7c0620e0000a04000556f281
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238362684) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b113ad6ab8ec41675aae041059d6ab8ec4000599e3b100000e0800000653820000b794e0810400b3aae
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x215ad568c0084eb55a301d95ad568c00816755a33b115ad6ab810456b5aae01d802cd68c0764eb55a3
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69875751598) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89585693) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ad675a9675016755beb55ceab2cd600140018000), (unpackWindows 5 3 5 0x1001d876200038000), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238362684) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69875751598) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89585693) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1150735277
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf1ab62e40038003715000f19a5c54003966d8b9728e0000a04000000328100000000600077000050c01dcd8cec900004669281
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dcd8d5b6ceeb55b1ace0000d8cd20c07700b36ab000136c667800055b199e00000194e080004d253823b940016678eeb4db1ace
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8d5b1980b3ab6336c6356966d8cd200140018000), (unpackWindows 4 3 5 0x1dc77280038000), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1214735277
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33400f1c03c430cd30333c0cc000c0c00cf00303031
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f23cf37f3cdfc33433cdccf370032
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcbcff20ffcb3ff203fcb0ff2ccfc8f3f2fcfc8cff2
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f300fcf03f330fccc0f3c00f800fec03fbc0f3
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 65935297
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2000c3f2cfc8ff2c3c4ccd00c300c03c7ccd
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 136335297
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd33c7cf1303403103c400c00c3030c0330f1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff380030f3b3ce3f3b3f23fcb0f2f3340f20fcbff2
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 139535297
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00c8c0d33c7cf13334c3103c700c00c303000c70f1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce000f3cec3383ce3f3bff2003b3f2c3c83f23fc80ce
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 149135297
noncomputable def c65tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30f3cc03f30cfcc30f30000c0c03003cc0cf30
noncomputable def c65tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30cf0cf3c300f0c00030c00cf00330f0c
noncomputable def c65tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c65tlll c65tllr
noncomputable def c65tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c430f1cc3c400f13fc33ff0c000c700f1
noncomputable def c65tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x337fcf10c0373cf1333c7ccf10f3c4fcf1
noncomputable def c65tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c65tlrl c65tlrr
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c65tll c65tlr
noncomputable def c65trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccdc3334cccdf3337f0cd0c33730cd3c3340ccd
noncomputable def c65trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcb03f230fcb00f23f337fccd003c803f2
noncomputable def c65trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c65trll c65trlr
noncomputable def c65trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38c3cef0f3803ceccfc8f3f2fcfcb03ce
noncomputable def c65trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0f03c330f0f00033cf3bf3ce0000c03c3
noncomputable def c65trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c65trrl c65trrr
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c65t⟩
theorem c65tlll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlll.values = true := by
  decide +kernel
theorem c65tllr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tllr.values = true := by
  decide +kernel
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c65tlll c65tllr (by decide +kernel) c65tlll_closed c65tllr_closed
theorem c65tlrl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlrl.values = true := by
  decide +kernel
theorem c65tlrr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlrr.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c65tlrl c65tlrr (by decide +kernel) c65tlrl_closed c65tlrr_closed
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trll.values = true := by
  decide +kernel
theorem c65trlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trlr.values = true := by
  decide +kernel
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c65trll c65trlr (by decide +kernel) c65trll_closed c65trlr_closed
theorem c65trrl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trrl.values = true := by
  decide +kernel
theorem c65trrr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trrr.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c65trrl c65trrr (by decide +kernel) c65trrl_closed c65trrr_closed
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 155535297
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3def7bd1000f1bdef44003d2f7bd101e638def44ee68071bd1000f7bd2f44003de97bd1000e000dc54000000328172b20001c54077000050c00000000601597000018072900000a05cac80038b9
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b9401c6998ee50000403000f1bd26e80770e346aa01dc38de8d8003c6f7a4e00017bde8780005e97a1e00014bde8780005ef438200017a50e0800052f438200017bd2878ee50005ca2
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ef7a5ef1bdef4b8e37bde801c40018000), (unpackWindows 5 3 5 0x395901dc77280038000), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 168335297
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c4c0d00c40f100c3030c0330f1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe3fcbff2c3c83f2cfc83fe
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 171535297
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdf0c8c0d33c7cf13337c3103c700c00c303000c70f1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe000f3fef3f83fe3ffbff2f0fb3f2c3c83f23fc8cfe
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 197135297
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cec338ff20fcb3f2ffcbccdc3c4ccd30c4030003300c03c4032
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 200335297
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cec338ff20fcb3f2ffcbccd0034ccd03c4030c030c31c3c4032
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 203535297
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cec33bff2cfc8ff200380323337ccd03c4030c030c31c3c43f2
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 213135297
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x273700105643cdc02d1590ee500b4cd89b9402d3360f3700105649b9402d3280ee50010cd800000000600077000050c3b9402d32826e50010cd8
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9cdc5a65aa673702196a901dc5a65aa4f3716996a9000e000dc5407702196a9520e0000a0556380002810000000ca04f3702196a9
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694824281444) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca40005a1e72ac0016879cab000038200000194e09cab00008163ce65a65cd673996997353ce60865cd6739821973501e65a65cd5ca40000382
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b940016d4e739d32d9ba3b94000100e6e50000b43000f4cb66e8079d32d9ba01e70cb66e8f39c32d9ba9ce70cb66e8f39d32d9ba
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009965498) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32617109301) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5a6410c80b4002000140018000), (unpackWindows 12 3 5 0x72ad39ccf3980f39cdc79b80774dca3b94e5200038000), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694824281444) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009965498) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32617109301) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 216335297
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf58c9c54ee500b2ba1000e000dc540004a32281000158c8a04003ca32715520e0000a0407716b1ac801dd1ac6b21cd70005ac800000000600077000050c01dd1946b200000003281
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7716b19363b94000100c00046b191e72900016478000465191e01dc595daa9ca4000038200000194e08003d6358b93b9a02d62e4003ca358b93b9a02c9d740004645382
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029908665) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xac6b28d405ad632946402ca35896b18ca200140018000), (unpackWindows 6 3 5 0x771dcd3b94e5200038000), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029908665) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 219535297
noncomputable def c74tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f310ccc733313ccc4cf0c000c0c00c30c303031
noncomputable def c74tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf13c3c43cf1cf3c430f13fcc400f1c03c730f1
noncomputable def c74tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c74tlll c74tllr
noncomputable def c74tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd0c33730cd0f3373ff1ccfc4f3f10ffc4fff1
noncomputable def c74tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332cf0c80332c0cc8cc32c00c80c32c30c83c32
noncomputable def c74tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c74tlrl c74tlrr
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c74tll c74tlr
noncomputable def c74trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2cfcc803f2c0fc8cf32cccc80f32c3cc83f32
noncomputable def c74trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce33c3800cec03380f0e00c3b030e30c3b0f0e
noncomputable def c74trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c74trll c74trlr
noncomputable def c74trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfce30f3833ceccf3803ce333383ccecf33b03ce
noncomputable def c74trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f0cc3c0f0f000333f383fcecff3b00c3
noncomputable def c74trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c74trrl c74trrr
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c74t⟩
theorem c74tlll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlll.values = true := by
  decide +kernel
theorem c74tllr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tllr.values = true := by
  decide +kernel
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c74tlll c74tllr (by decide +kernel) c74tlll_closed c74tllr_closed
theorem c74tlrl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlrl.values = true := by
  decide +kernel
theorem c74tlrr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlrr.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c74tlrl c74tlrr (by decide +kernel) c74tlrl_closed c74tlrr_closed
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trll.values = true := by
  decide +kernel
theorem c74trlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trlr.values = true := by
  decide +kernel
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c74trll c74trlr (by decide +kernel) c74trll_closed c74trlr_closed
theorem c74trrl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trrl.values = true := by
  decide +kernel
theorem c74trrr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trrr.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c74trrl c74trrr (by decide +kernel) c74trrl_closed c74trrr_closed
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 222735297
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2003cb00f2cc334300d0c33400320c3c400f1c03c4c00c000c0c0300c0c730f1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0333c0c3f0303c0f030330c0f0f03c000f03ce30f3b00ce30fc800ce00f380303
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 229135297
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13334c3100c300c30300f1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0fe000fff20fcb3f23fc80fe
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 232335297
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c4c0d30c40f100c3030c0330f1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe000c3fecff8ffeffc80fe0fcb3f23fcb0fe
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 235535297
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccdf334032f0c40f100c300c30c70f1
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fe33fbcfe30fbc3ecfc8ff2ffc80fe
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 251535297
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fb0fe3fc83f2cfcbff2f3370f13334c3100c300c03c4032
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 254735297
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd00c80f100c300c30c70f1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f0fe3fcbff203f8003
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 257935297
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2000c3f2cfc8ff2c3c4ccd00c300c03c7ccd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 392335297
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdc0300f100c303000330f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ce3f3bfce3fcbff2f3343f2cfc83ce
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 395535297
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c8cf1f3c4ccd30c40f100c3030c0330f1
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce000c3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
