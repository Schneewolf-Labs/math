import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c509M : Machine 4 := unpackMachine4 150343287
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22a0009e56187800028100000008a051578000589022002cb58008816f2d60000000004000040172854001125ca1500885ef2d60
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21878005bc9022b7969ed4004165a6c100117969b0510c5ef27ad44300001eb510c00b27ad44305bc9eb408a965a7b5
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1074027165) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22a002e4f8000004538200012d37a8910c000593e455e5bc97a5157def25e9861e5bdef26187def7bc9455e02c97a40044b4daf5
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x885e4bc4b0001a6f500c088000bc4b0220592f12d10c5ef793e022b792e4f910c00b793e44305bde4f800008a7403
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37201688894) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2304116489161) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbcb4596af7b96f7016f7bc8b7900b2969b792cb25800b008a00140010000), (unpackWindows 5 3 5 0x2218022a04400040000), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1074027165) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37201688894) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2304116489161) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 150343327
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3df3c7c31fcc7ff1fc3030c3c30c0c000000cf030031
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0fcce03c8cce3f383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 150343347
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3df3c4f31fcc7ff130c7f0c00c430c00003003c33c31
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c3f3380ce3338fcefff43fd3ff4cfdfcf40fdf3f40f2
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 150343367
noncomputable def c512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0cfc300313033c0c0000300003030c
noncomputable def c512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3df3c4ff13cc7f3133c7ff1
noncomputable def c512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c512tll c512tlr
noncomputable def c512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00c80f2f3f43fdfcf40fd33f4ffd
noncomputable def c512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fccef0380ce33383ce
noncomputable def c512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c512trl c512trr
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tll_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tll.values = true := by
  decide +kernel
theorem c512tlr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tlr.values = true := by
  decide +kernel
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c512tll c512tlr (by decide +kernel) c512tll_closed c512tlr_closed
theorem c512trl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trl.values = true := by
  decide +kernel
theorem c512trr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trr.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c512trl c512trr (by decide +kernel) c512trl_closed c512trr_closed
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 150343387
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f13ffc40f313c3c4fcf1000c4f03100000030c03c300331
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0300f0c30ce0cf383fce033f400f20ccf43f3d003f40cf2
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 150343427
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc00cf3cc000003003300fc0
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4ff1ffc4cf100c7c31fcc7cf1
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c514tll c514tlr
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff3bcce03c8cce0f38ffdf3f43fd03f433d3cf7f3d33f7ffd
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 150343447
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d3fc4cf1f3c7ff1f0c7f3c00c433c00003003cf3f31
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c30f38ccef338fcefff43fd3ff4cfdfcf40fdf3f40f2
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 150343487
noncomputable def c516tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03f3000fc0333000000003000cc00f300
noncomputable def c516tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf3333c3ccf3c33cffc00033c30cf0333c
noncomputable def c516tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65280) c516tllll c516tlllr
noncomputable def c516tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c7ff3c000c73f3c33cf3cf3c0fcf0ff3c
noncomputable def c516tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc43331cccc4fc31fc0c40c31cf0c7fc31
noncomputable def c516tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c516tllrl c516tllrr
noncomputable def c516tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c516tlll c516tllr
noncomputable def c516tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c4f0f1fc3c7ff310fcc73f313fcc730f1
noncomputable def c516tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4fff1fffc7f3f1ff3c733f13cfc73ff1
noncomputable def c516tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c516tlrll c516tlrlr
noncomputable def c516tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f4cc3df30f7f03d0c0f7303d3c0f40c3d
noncomputable def c516tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf7333d3ccf7c33d3f0f7fc3d30cf4333d
noncomputable def c516tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212029) c516tlrrl c516tlrrr
noncomputable def c516tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c516tlrl c516tlrr
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c516tll c516tlr
noncomputable def c516trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f400fd303f4ff3df3cf43f3dcfcf7ff3d
noncomputable def c516trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3f73cfd3f3f4ccfd3c3f7f0fd033f7ccfd
noncomputable def c516trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c516trlll c516trllr
noncomputable def c516trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff7cffdcfff7f3fdf0ff733fd3cff4cffd
noncomputable def c516trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3338f0cefc33830ce003c8c0cef033b30ce
noncomputable def c516trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c516trlrl c516trlrr
noncomputable def c516trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c516trll c516trlr
noncomputable def c516trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38c3cef0f38fccef33383ccecf33bfcce
noncomputable def c516trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3b3fce3ff3bcfce3cf3bf3ce33f383fce
noncomputable def c516trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c516trrll c516trrlr
noncomputable def c516trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff0f3fc33ff0ff3c3ccf0cf3c30ff0c03c33f30ffcc30f30f30c33c30ff0c3cf30c33c3
noncomputable def c516trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c516trrl c516trrr
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c516t⟩
theorem c516tllll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tllll.values = true := by
  decide +kernel
theorem c516tlllr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlllr.values = true := by
  decide +kernel
theorem c516tlll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65280) c516tllll c516tlllr (by decide +kernel) c516tllll_closed c516tlllr_closed
theorem c516tllrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tllrl.values = true := by
  decide +kernel
theorem c516tllrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tllrr.values = true := by
  decide +kernel
theorem c516tllr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c516tllrl c516tllrr (by decide +kernel) c516tllrl_closed c516tllrr_closed
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c516tlll c516tllr (by decide +kernel) c516tlll_closed c516tllr_closed
theorem c516tlrll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrll.values = true := by
  decide +kernel
theorem c516tlrlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrlr.values = true := by
  decide +kernel
theorem c516tlrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c516tlrll c516tlrlr (by decide +kernel) c516tlrll_closed c516tlrlr_closed
theorem c516tlrrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrrl.values = true := by
  decide +kernel
theorem c516tlrrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrrr.values = true := by
  decide +kernel
theorem c516tlrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212029) c516tlrrl c516tlrrr (by decide +kernel) c516tlrrl_closed c516tlrrr_closed
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c516tlrl c516tlrr (by decide +kernel) c516tlrl_closed c516tlrr_closed
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trlll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trlll.values = true := by
  decide +kernel
theorem c516trllr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trllr.values = true := by
  decide +kernel
theorem c516trll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c516trlll c516trllr (by decide +kernel) c516trlll_closed c516trllr_closed
theorem c516trlrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trlrl.values = true := by
  decide +kernel
theorem c516trlrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trlrr.values = true := by
  decide +kernel
theorem c516trlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c516trlrl c516trlrr (by decide +kernel) c516trlrl_closed c516trlrr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c516trll c516trlr (by decide +kernel) c516trll_closed c516trlr_closed
theorem c516trrll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrll.values = true := by
  decide +kernel
theorem c516trrlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrlr.values = true := by
  decide +kernel
theorem c516trrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c516trrll c516trrlr (by decide +kernel) c516trrll_closed c516trrlr_closed
theorem c516trrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrr.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c516trrl c516trrr (by decide +kernel) c516trrl_closed c516trrr_closed
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 150343527
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00000c00f00f3c
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc40310ff0ffcfff3c31
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c517tll c517tlr
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff38ccefff40f2f3383fd33f7cfdfcf4c3df0f4f3d03f4ffd
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 150343547
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf7ff103c7cf130f4031f0c4f3c000033cfcf3f31
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0fcce0fc8cce3f38ffdfff7cfd03f4cfd0ff40f2
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 150343567
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf7ff1fcc7cf130f7f3c00c433c00003003cf3c31
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0fcce0338cce3f38ffdfff7cfd03f4cfd0ff40f2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 150343587
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c4f031030c40f3c000000f0000cf00031
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc433f13cfc43cf13fcc430f13c3c4fcf1
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f43f3d003f4333d0c0f43c3d00cf40f3d
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c3fce0330c33ce0c3383cce00f380fce
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 153543207
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d3fc7ff1f0f7f3133c7c3100000310cc7cf1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0c3ce333bcce3f38ffdfff7cfd03f4cfd0ff40f2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 156743207
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c7c31000003130c4f31
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f433d00f4c3df0f4f3d
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383323ff7ffd00c80f2
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fccefc380ce33383ce
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 1439943207
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c7c310cc43c000000c0c3033c0
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7ff103c7cf10fc4c3d
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c523tll c523tlr
noncomputable def c523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3380f20fc8ffd33f7cfd0ff7ffd
noncomputable def c523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c303f338fceff383c3
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523trl.values = true := by
  decide +kernel
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523trr.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 7839943207
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc4303d3c3c4fcf13cfc4fc313ccc40031000000c003c0c4ff31
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0cf383fce00f0c00f20c33800fd0ccf43f3d033f43cce
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 14239943207
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c7c3103c4fc00000cc0f303fc0
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d0fc4ff1ffc7c3d
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33380f20fc8ffd33f7cfd0ff7ffd
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc3030f38fceff383c3
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 20639943207
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d0ccf4fcf13cfc4fff13c0c40331000000cc0000c4f0f1
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3fce00f0c033f033c830ce003f40cfd003c833ce
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 166343227
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83c303f80fd03c8cfef0c403130c4c0c0003000f030c3d
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 166343287
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf0fc00300f0c30fe003cbc0f2cc3f800fd0c0f7303dc00c400003c03000313c0c7c0fd
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 166343327
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0f0cc3d03f40f2f030031000000c3033c31
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 166343527
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1fcc7cf1f0c7ffc00c43310ff0cfcf3f3c3c00003c0fcf0ffc
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ffbffe33fbffd03cbcfe0ff4cfdf3f7f3df0f4f3d03f4ffd
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 1455943207
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3f80fe33f83c303f7c3130f4031000300030c40f2
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 14255943207
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fc3f03c8cfef3f8c3df0f40310003c00f0c40fd
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 182343227
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0f0cc3d03f40f20f30031000000c0333c31
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 182343247
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f40f233fbc3100003cc00c4c3d
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 182343267
noncomputable def c535tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313f33fcc00c7fc000003c03f003cc
noncomputable def c535tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4ff1fcc4cf1f3c7ff1
noncomputable def c535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c535tll c535tlr
noncomputable def c535trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8ffdfff7cfdfcf40fd33f43fd
noncomputable def c535trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefff83fec3f8cfef3fb3fe
noncomputable def c535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c535trl c535trr
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535tll_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tll.values = true := by
  decide +kernel
theorem c535tlr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tlr.values = true := by
  decide +kernel
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c535tll c535tlr (by decide +kernel) c535tll_closed c535tlr_closed
theorem c535trl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trl.values = true := by
  decide +kernel
theorem c535trr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trr.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c535trl c535trr (by decide +kernel) c535trl_closed c535trr_closed
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 182343327
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc7f31f3c40313f33fccf0c7f0c0c30f0c30300000c0000cf0303cc
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ffbffe33fbffd03cbcfe0ff4cfdf3f7f3df0f4f3d03f4ffd
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 182343347
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dffc4c3df3c7f3133c4ff1f0c7fcc00c43cc00003c03f30331
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ffbffef3f80f233f83fe3ff7cfd0ff40fd3cf7f3d33f7ffd
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 182343367
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c43cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ff100f4c3d33c7cf10cc4f31fcc4ff1
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff433233f7cfd3cf7f3d03f43fd
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 182343427
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0003c00f0f3cfc
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3f80fdf0c4c3df0f40f2
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 182343447
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfef3f40fd33f40f230f4031f0c4ffc00003fcfff3c3d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 182343467
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f40f233fbc3100003fc00c4c3d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 182343527
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7cf10cc7f31ffc7ffc00c43fc00003c03ff3c31
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0fcfe03c8cfe3ff83fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 182343547
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3dfff003100003fc3ff3c31
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc8cfef3fbffdf3f43fd3ff40f2
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 182343567
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3dffc7f31f3c4c3df0c7ffc00c43fc00003c03ff0331
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c30ff8cfef3f8ffe03c8ffdfff7cfd03f4cfd0ff43f2
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 185543207
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfefff43fd3ff40f233f7c3d03f7c31000003130f7cfd
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 188743207
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4c3d0000031f0c7c3d
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8cfefff40f20fcbcfe
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 7871943207
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f4ff313cfc4fff13c0c40c31000000f00000c4fc31
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c3ffe00f0c03cf003c830fe0fcf400fd033f43cfe
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 20671943207
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3d3cfc4fff10c0f4f031000000fc0000c40f31
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c300ffc30fe033f400f2033c83ffe
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 134351227
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f230380ce00c4c31000300000300fd
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 134351247
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f230380ce00c4c31000300000300fd
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 134351287
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f0c0f230380ce00c4c31000300000300fd
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 134351327
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f230380ce00c4c31000300000300fd
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 134351347
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f230380ce00c4c31000300000300fd
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 134351387
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f0c0f230380ce00c4c31000300000300fd
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 134351447
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f230380ce00c4c31000300000f00fd
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 134351527
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf00c00003000cc030c0
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0e03380f20cc4f3103f4c0e
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 134351547
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf1cff003130c40fcc3f003c0003000c0f03fc
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0f0c0ce33383ce03c83f23fc40fd0ff4c0e
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 134351567
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f230380ce00c4c31000300000f00fd
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 7817551207
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c31ccc4f000000300cc00031
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff733d00f703d0cf40fd
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce3038f0e0338cf23cc80f2c3c8ff2
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc33f383c3cf0c0cf
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 20617551207
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4331ccc4fc000003c0cf00031
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff433dcfc403dc0f733d
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce3038f0e0338cf23cc80f2c3c8ff2
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc33f383c3cf0c0ff
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 7820751207
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf40fd00f703d0cf4031c0c730000003003c00c31
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb3323cc80f2c0c8c320ff73fd00c8332
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383ce3c380cec338c0e0c3800ecfc8ff2c03b30e
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfc3033f0cf330c3c33f380c3c30f3c3
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 20620751207
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f433dccc4f3100f4031c0c73c000003c03f00331
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f20ccb3323cc8032c0c83fd03f70fdcff4c32
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc338ccecc38f0e033b00e3038ff20fcb3f2003830e
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3f0c0ffc3fccc30f0c0c3cf38fcec30f3c3
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 143951207
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0cc0030c03b300e00f0cc0fd003cb0031000000031003f4c0f2
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 150351227
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400000300fd
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 150351247
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400000300fd
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 150351287
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e000c0fd000000c00c40f2
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 150351327
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400000300fd
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 150351347
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400000300fd
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 150351387
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e000c0fd000000c00c40f2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 150351447
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c303c8c0e3c38c313cc403c000030000c40fd
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 150351527
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f23038f0e00c433100000c000f00fd
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 150351547
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c33c383f23038cce0ff40f103f433c000003c00c40f2
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 150351567
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400000f00fd
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1439951207
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30383c303f400000c40f2
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 2726351207
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c3d03f70fdc0c403d0003c0000c703d
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c0cfc33cccf0f0f3c3c3c8cf230f8fc3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 4006351207
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f70031000f4f000000003000cc0000031
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c83032cc0cb00fd0c0f7303d003f4c0fd
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c303ecc0fb003ec03c8c0f2000f8c03e
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cc0cf0c33c00cf30f0c33c3ccf0f00cf
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 5286351207
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb0fdf0c80f2c0c4c3d0003c0000c40fd
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cf333c3cf3f0c00f000c3c3cf0f00f
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 9126351207
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c800f2003f40f3d0fcf40cfd0c0f4003103cc4f3c000000f0003ff00033d
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c30cf0fcf803c300f3c3ff23ffc833f2033c83cf23cfc8303e
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 10406351207
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc80f3d003f4f032000c4303d00000f0000c300033d
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03c30c33c03cf0c0f8033e0c3c833f20ffc80cc3
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 11686351207
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf032003f40cfd0ccf40f310c0f43f3d000c4f3c03ff00f0c000000f0003f3000331
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0c33c33cf00c3c0c0300f0c0f0f0ccf8fff20c0f8fcf23c3c80cf23cfc83f3e
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 15526351207
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03c8c3e0f0fc3d03f40310003c0030f7c32
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 16806351207
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e03c8c3e0f0fc3d03f40310003c0030f7c32
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 18086351207
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80fdf0c80f2c0c4c3d0003c0000c7c3d
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc030f0ccff
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 182351227
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230f8031000000c03300fd
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 182351267
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83c300f8c3e0cf833103f40cc00000c000c40f2
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 182351327
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c8c3e3cf8031000030003300fd
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 182351347
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c8c3e3cf833100000cc00c40fd
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 182351387
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ff830330f80f20fc8cfe03f40f10fc43cc00000cc00c43fd
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 182351467
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e00c400003f00fd
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 182351527
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c33cf80f230f8cfe03f40310cc40fc00003c00ff03fd
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 182351547
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e03c83f233f83f103f43fc00000fc00c43fd
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 182351567
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c30fc8c3e33f80fd0ff43fc00000fc00c40f2
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 182351587
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e00c400003f00fd
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 185551207
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83c303f400000c40f2
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 188751207
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c303f8cfe0ff80f20fc80fd00000310ff4c3e
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1423959207
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0ce0f0c00f30c40fd000300000c40f2
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 1430359207
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03380fd03c83c330c70c000c43000003000cc00f31
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 1433559207
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03380fd03c83c30cc403130c73000003000c300f31
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 1455959207
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80fe0f0cc31000300000c40fd
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 1462359207
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc4303103cc4c3c000000c00000f000031
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c03c30c03c00fe033f400f2033c80cfe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 1471959207
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80fe0f0cc31000300000c40fd
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 3990359207
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c703130c7331cc00f000000c000c00031
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb3fdc0cb33203f70fd00f703dccf43fd
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3cec03b30e33cb3f23fc80ce
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3f0cc0f330c3c3cf0cf0f
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 4022359207
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31c3c70310cc7331cf00fc00000cc00f00031
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb3fdc0cb33203f70fdc0f433dccf43fd
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fe0ffb3fec0fb33e33cb3f23fc80fe
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3f0cc0f330c3c3cf0cf0f
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 7811159227
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400000300fd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 7811159247
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400000300fd
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 7811159267
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12b64e080866e56afd00000114e099556fbbec90001b95b28595500bbec90218000abf40040045a9d65540000a0400000022810010013a150000000010000105dcacc00047772b3000112b3a1500044ad9a9d
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8aee56767432a5dc956d0caf77255b021802ee55c004005f64300112b7d90c0866fbb957432a000142c00008a740300016c9d00c0880002fba432a5df76a90caf77ddaa0221b95bee808a8002717
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153869831594) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xeefa5df77dd80bb95b3b95bbb91772008a00140010000), (unpackWindows 4 3 5 0x432a04300040000), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153869831594) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 7811159287
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0030f0c0fd000000c00c40f2
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 7811159327
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400000300fd
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 7811159347
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400000300fd
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 7811159367
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfd030f400fd33fc4cf3130fc4003d030c40031300c4000c000000f0003030cc31
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0f03c03c30c03c3f0f0fc0c30030f00c3cf2003c830f20ffc800c3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 7811159387
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0030f0c0fd000000c00c40f2
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 7811159427
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3d30fc4cff1330c4c031030c4cf31030f03f00000f03c0000000300003c000031
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0fc3c03cf0c03c3f0300f0c3c0f0c00c3cf20ffc800f2003f40cfd0c3c83c03
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 7811159467
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c0cf03c83c3303c0fd30c803c000030000c4f32
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 7811159487
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd033f4c3f1330c4cf3133fc40031300c4003c000000f00030f00c31
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0c03c3c0f0fc3c3c030fc0c3ff20c3c83cf20c00c03c3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 7811159527
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f20f0cc0f00c433100000c000f00fd
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 7811159547
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3f20f0cf0f0ff40f103f433c000003c00c40f2
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 7811159567
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400000f00fd
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 7811159587
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f400fd33fc4cf3130fc4003d030c40031300c4003c000000f00030f0cc31
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0f03c03c30c03c3f0f0fc0c30030f00c3cf2003c830f20ffc800c3
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 9091159207
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f4003d030f400fd03cc4c3f1000000031300c4cff1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c300f0fc3c03cf0c00c3f030c3c80cf20ffc803c3
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 10374359207
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00383c303f400000c40f2
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 10390359207
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00383c303f400000c40f2
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 10422359207
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c03e0f0cc0f0cc40fd00000c000c40f2
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 14211159227
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f40f230f7c3d03f7ccc00c700c0003c003333031
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fc3ffcfff3c33f0fc0333cbcf20f0ffc3
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 14211159327
noncomputable def c624tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000f0033c003f000f000000003000cc0000c00
noncomputable def c624tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030c00cf0030ffc03c300fcc03cf00000c
noncomputable def c624tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65280) c624tllll c624tlllr
noncomputable def c624tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333c0c3f033cc0c3c0300c0c330303c0c
noncomputable def c624tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30cf0cf3c30f30cf0c30330cccc300f0c
noncomputable def c624tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c624tllrl c624tllrr
noncomputable def c624tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c624tlll c624tllr
noncomputable def c624tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cccf330fccc0cf30f0cc3fc3030cccc3303ccc
noncomputable def c624tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c7c031330c400310ff333fcc3ff30c031
noncomputable def c624tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c624tlrll c624tlrlr
noncomputable def c624tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc4ccf1f33c4c0f1f0cc4cf31f3cc7c0f1
noncomputable def c624tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f4303dcc0f4c03d33fc7cff1000f7c03d
noncomputable def c624tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c624tlrrl c624tlrrr
noncomputable def c624tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c624tlrl c624tlrr
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c624tll c624tlr
noncomputable def c624trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3dcccf4cf3df3cf7c33d0f0f73c3d30cf4333d
noncomputable def c624trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff7ccfd30ff40cfd003f4c0fdf03f4ccfd
noncomputable def c624trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c624trlll c624trllr
noncomputable def c624trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c83cf2cf3cb30f2f3ff400f20c3c8f0f2
noncomputable def c624trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c3003cc00f3ff2ccfc8f3f20ffc8fff2
noncomputable def c624trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c624trlrl c624trlrr
noncomputable def c624trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c624trll c624trlr
noncomputable def c624trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30cff03cc30cf303cf00cfc03ccc0f3f03
noncomputable def c624trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fcffc30c0fcf3c33f30c03c3ccf0f3fc3
noncomputable def c624trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c624trrll c624trrlr
noncomputable def c624trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff30ffcf3fc3f3fcf0fc333fcccff3f3f
noncomputable def c624trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffffcfff0fffc0ffff0ffc33ffccffccfff
noncomputable def c624trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c624trrrl c624trrrr
noncomputable def c624trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15423) c624trrl c624trrr
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248893) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30fc300), c624t⟩
theorem c624tllll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tllll.values = true := by
  decide +kernel
theorem c624tlllr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlllr.values = true := by
  decide +kernel
theorem c624tlll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65280) c624tllll c624tlllr (by decide +kernel) c624tllll_closed c624tlllr_closed
theorem c624tllrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tllrl.values = true := by
  decide +kernel
theorem c624tllrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tllrr.values = true := by
  decide +kernel
theorem c624tllr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c624tllrl c624tllrr (by decide +kernel) c624tllrl_closed c624tllrr_closed
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c624tlll c624tllr (by decide +kernel) c624tlll_closed c624tllr_closed
theorem c624tlrll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrll.values = true := by
  decide +kernel
theorem c624tlrlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrlr.values = true := by
  decide +kernel
theorem c624tlrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c624tlrll c624tlrlr (by decide +kernel) c624tlrll_closed c624tlrlr_closed
theorem c624tlrrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrrl.values = true := by
  decide +kernel
theorem c624tlrrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrrr.values = true := by
  decide +kernel
theorem c624tlrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c624tlrrl c624tlrrr (by decide +kernel) c624tlrrl_closed c624tlrrr_closed
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c624tlrl c624tlrr (by decide +kernel) c624tlrl_closed c624tlrr_closed
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trlll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trlll.values = true := by
  decide +kernel
theorem c624trllr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trllr.values = true := by
  decide +kernel
theorem c624trll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c624trlll c624trllr (by decide +kernel) c624trlll_closed c624trllr_closed
theorem c624trlrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trlrl.values = true := by
  decide +kernel
theorem c624trlrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trlrr.values = true := by
  decide +kernel
theorem c624trlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c624trlrl c624trlrr (by decide +kernel) c624trlrl_closed c624trlrr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c624trll c624trlr (by decide +kernel) c624trll_closed c624trlr_closed
theorem c624trrll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrll.values = true := by
  decide +kernel
theorem c624trrlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrlr.values = true := by
  decide +kernel
theorem c624trrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c624trrll c624trrlr (by decide +kernel) c624trrll_closed c624trrlr_closed
theorem c624trrrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrrl.values = true := by
  decide +kernel
theorem c624trrrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrrr.values = true := by
  decide +kernel
theorem c624trrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c624trrrl c624trrrr (by decide +kernel) c624trrrl_closed c624trrrr_closed
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15423) c624trrl c624trrr (by decide +kernel) c624trrl_closed c624trrr_closed
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248893) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 14211159447
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c4c3df0f7cfc0003c0033f0031
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3c333cbcf2f00cc3f
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
