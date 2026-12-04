import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4976M : Machine 4 := unpackMachine4 4888643577
noncomputable def c4976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c100c83320004c0100c00fc0ff0f01
noncomputable def c4976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf33fccccfcf38c33c03b30ec338f33
noncomputable def c4976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4976tl c4976tr
noncomputable def c4976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4976t⟩
theorem c4976tl_closed : every (GhostNGram.checkLocal c4976M c4976S 1) c4976tl.values = true := by
  decide +kernel
theorem c4976tr_closed : every (GhostNGram.checkLocal c4976M c4976S 1) c4976tr.values = true := by
  decide +kernel
theorem c4976t_closed : every (GhostNGram.checkLocal c4976M c4976S 1) c4976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4976tl c4976tr (by decide +kernel) c4976tl_closed c4976tr_closed
noncomputable def c4976 : VerifiedNonhalting4 := ⟨c4976M,
  GhostNGram.check_neverHalts c4976M c4976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4976t_closed)⟩
noncomputable def c4977M : Machine 4 := unpackMachine4 4895043577
noncomputable def c4977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333cf33cf38c3333cf30e0fcb00e030403003f03fc0ccb0ce
noncomputable def c4977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4977t⟩
theorem c4977t_closed : every (GhostNGram.checkLocal c4977M c4977S 1) c4977t.values = true := by
  decide +kernel
noncomputable def c4977 : VerifiedNonhalting4 := ⟨c4977M,
  GhostNGram.check_neverHalts c4977M c4977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4977t_closed)⟩
noncomputable def c4978M : Machine 4 := unpackMachine4 4901443577
noncomputable def c4978t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf03fc8c0fe0c3cc00c1000c3303c00ff00332
noncomputable def c4978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4978t⟩
theorem c4978t_closed : every (GhostNGram.checkLocal c4978M c4978S 2) c4978t.values = true := by
  decide +kernel
noncomputable def c4978 : VerifiedNonhalting4 := ⟨c4978M,
  GhostNGram.check_neverHalts c4978M c4978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4978t_closed)⟩
noncomputable def c4979M : Machine 4 := unpackMachine4 4920643577
noncomputable def c4979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333f3feccfb0fe33cf03e0cc83f233040300ff00c13f0433e
noncomputable def c4979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4979t⟩
theorem c4979t_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979t.values = true := by
  decide +kernel
noncomputable def c4979 : VerifiedNonhalting4 := ⟨c4979M,
  GhostNGram.check_neverHalts c4979M c4979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4979t_closed)⟩
noncomputable def c4980M : Machine 4 := unpackMachine4 4927043577
noncomputable def c4980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8cf33fcc3f2c0f80c100c03fc0ccb0fe
noncomputable def c4980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4980t⟩
theorem c4980t_closed : every (GhostNGram.checkLocal c4980M c4980S 1) c4980t.values = true := by
  decide +kernel
noncomputable def c4980 : VerifiedNonhalting4 := ⟨c4980M,
  GhostNGram.check_neverHalts c4980M c4980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4980t_closed)⟩
noncomputable def c4981M : Machine 4 := unpackMachine4 6149443577
noncomputable def c4981tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c10ff33fc3ff33f003f30f000c00f00fc30fc
noncomputable def c4981tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8f32fcc83f2ff043320f073c13f07332
noncomputable def c4981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4981tll c4981tlr
noncomputable def c4981trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccfceff38033fc383ce0c3b30e3c3b3ce
noncomputable def c4981trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfffcc00fc03cccf
noncomputable def c4981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c4981trl c4981trr
noncomputable def c4981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4981tl c4981tr
noncomputable def c4981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4981t⟩
theorem c4981tll_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981tll.values = true := by
  decide +kernel
theorem c4981tlr_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981tlr.values = true := by
  decide +kernel
theorem c4981tl_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4981tll c4981tlr (by decide +kernel) c4981tll_closed c4981tlr_closed
theorem c4981trl_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981trl.values = true := by
  decide +kernel
theorem c4981trr_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981trr.values = true := by
  decide +kernel
theorem c4981tr_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c4981trl c4981trr (by decide +kernel) c4981trl_closed c4981trr_closed
theorem c4981t_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4981tl c4981tr (by decide +kernel) c4981tl_closed c4981tr_closed
noncomputable def c4981 : VerifiedNonhalting4 := ⟨c4981M,
  GhostNGram.check_neverHalts c4981M c4981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4981t_closed)⟩
noncomputable def c4982M : Machine 4 := unpackMachine4 6155843577
noncomputable def c4982tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff0cffcf0ff303fc30ff00ffcc03f3c0f0003f300f0000c000f0303c003fc
noncomputable def c4982tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c13cf07c3c1c0f04c3c10cf0400c1c0304fffc0fff33ffcffff003c1
noncomputable def c4982tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c4982tlll c4982tllr
noncomputable def c4982tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc803f2cfccbcf320fcc8ff32c3ccbc33203ccb0332000c8033230cc8cf32
noncomputable def c4982tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ec3c3bfff2cffc8fff200038cff2f3fc80ff230fcbc3f2c3fc83ff2
noncomputable def c4982tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c4982tlrl c4982tlrr
noncomputable def c4982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c4982tll c4982tlr
noncomputable def c4982trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f38cfcef0f3b03ce30f380fcec033bff0e0033b3f0ef3c383f0e3fc3803ce
noncomputable def c4982trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcc33f30c3cf30f3ccfcc0033c00ccffce0ff3b3fcefff383033
noncomputable def c4982trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c4982trll c4982trlr
noncomputable def c4982trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f03cf0c33cc0cff033f30cf0033f000f3003ffff3cffccfff30003f00cf
noncomputable def c4982trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3ff3cf03f3f33cff0f3c33cf3cf3f0fcf
noncomputable def c4982trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50127) c4982trrl c4982trrr
noncomputable def c4982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c4982trl c4982trr
noncomputable def c4982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c4982tl c4982tr
noncomputable def c4982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4982t⟩
theorem c4982tlll_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tlll.values = true := by
  decide +kernel
theorem c4982tllr_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tllr.values = true := by
  decide +kernel
theorem c4982tll_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c4982tlll c4982tllr (by decide +kernel) c4982tlll_closed c4982tllr_closed
theorem c4982tlrl_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tlrl.values = true := by
  decide +kernel
theorem c4982tlrr_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tlrr.values = true := by
  decide +kernel
theorem c4982tlr_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c4982tlrl c4982tlrr (by decide +kernel) c4982tlrl_closed c4982tlrr_closed
theorem c4982tl_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c4982tll c4982tlr (by decide +kernel) c4982tll_closed c4982tlr_closed
theorem c4982trll_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982trll.values = true := by
  decide +kernel
theorem c4982trlr_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982trlr.values = true := by
  decide +kernel
theorem c4982trl_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c4982trll c4982trlr (by decide +kernel) c4982trll_closed c4982trlr_closed
theorem c4982trrl_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982trrl.values = true := by
  decide +kernel
theorem c4982trrr_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982trrr.values = true := by
  decide +kernel
theorem c4982trr_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50127) c4982trrl c4982trrr (by decide +kernel) c4982trrl_closed c4982trrr_closed
theorem c4982tr_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c4982trl c4982trr (by decide +kernel) c4982trl_closed c4982trr_closed
theorem c4982t_closed : every (GhostNGram.checkLocal c4982M c4982S 2) c4982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c4982tl c4982tr (by decide +kernel) c4982tl_closed c4982tr_closed
noncomputable def c4982 : VerifiedNonhalting4 := ⟨c4982M,
  GhostNGram.check_neverHalts c4982M c4982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4982t_closed)⟩
noncomputable def c4983M : Machine 4 := unpackMachine4 6159043577
noncomputable def c4983tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff3c3fc03ff30ffc00ff303fc000c000f0c03c0c3fc
noncomputable def c4983tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c1c030403c1c0f07fffc0fff33ffc3fff000c1
noncomputable def c4983tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c4983tlll c4983tllr
noncomputable def c4983tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc8cf32f3cc83f32f0cc80f3200ccb033230ccb0f32
noncomputable def c4983tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20ffcb3ff23ffc8cff2ffcc80ff2c3fcbcff2
noncomputable def c4983tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c4983tlrl c4983tlrr
noncomputable def c4983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246721) c4983tll c4983tlr
noncomputable def c4983trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cfffce000cc30f30ff3b3fcec3f38cfcef3f38ffce
noncomputable def c4983trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3ffcffff30003c3ff3ccfccf3f3fcfcf3ff3
noncomputable def c4983trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c4983trll c4983trlr
noncomputable def c4983trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cf30f3fc3cf0cf3c03cfc033cc0cff033f03cf
noncomputable def c4983trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c4983trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c4983trrl c4983trrr
noncomputable def c4983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c4983trl c4983trr
noncomputable def c4983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c4983tl c4983tr
noncomputable def c4983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4983t⟩
theorem c4983tlll_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tlll.values = true := by
  decide +kernel
theorem c4983tllr_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tllr.values = true := by
  decide +kernel
theorem c4983tll_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c4983tlll c4983tllr (by decide +kernel) c4983tlll_closed c4983tllr_closed
theorem c4983tlrl_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tlrl.values = true := by
  decide +kernel
theorem c4983tlrr_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tlrr.values = true := by
  decide +kernel
theorem c4983tlr_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c4983tlrl c4983tlrr (by decide +kernel) c4983tlrl_closed c4983tlrr_closed
theorem c4983tl_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246721) c4983tll c4983tlr (by decide +kernel) c4983tll_closed c4983tlr_closed
theorem c4983trll_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983trll.values = true := by
  decide +kernel
theorem c4983trlr_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983trlr.values = true := by
  decide +kernel
theorem c4983trl_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c4983trll c4983trlr (by decide +kernel) c4983trll_closed c4983trlr_closed
theorem c4983trrl_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983trrl.values = true := by
  decide +kernel
theorem c4983trrr_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983trrr.values = true := by
  decide +kernel
theorem c4983trr_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c4983trrl c4983trrr (by decide +kernel) c4983trrl_closed c4983trrr_closed
theorem c4983tr_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c4983trl c4983trr (by decide +kernel) c4983trl_closed c4983trr_closed
theorem c4983t_closed : every (GhostNGram.checkLocal c4983M c4983S 2) c4983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c4983tl c4983tr (by decide +kernel) c4983tl_closed c4983tr_closed
noncomputable def c4983 : VerifiedNonhalting4 := ⟨c4983M,
  GhostNGram.check_neverHalts c4983M c4983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4983t_closed)⟩
noncomputable def c4984M : Machine 4 := unpackMachine4 6165443577
noncomputable def c4984tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xdf138200000190e08000486438201d804e756400000032010001190c80407646b9d59000e9cbe3d0ecb0009ca83b2cf8d72a0000006f89c000000006000003e32180000121be270003d72f8f4
noncomputable def c4984tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1fa04e5fac07ec6b97eb000f21bd91c0764643b3f000e01bd91d96565f1acb000f190de4cecb3e3250f000e000de4d9650000483000e9cebac8003d73aeb23b2c000143c0760003b3f
noncomputable def c4984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106895646) c4984tl c4984tr
noncomputable def c4984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46b90272f8d5f1965f1ae5e9cbe437806f0013190c0018000), (unpackWindows 4 3 5 0x3b2c03b00038000), c4984t⟩
theorem c4984tl_closed : every (GhostNGram.checkLocal c4984M c4984S 2) c4984tl.values = true := by
  decide +kernel
theorem c4984tr_closed : every (GhostNGram.checkLocal c4984M c4984S 2) c4984tr.values = true := by
  decide +kernel
theorem c4984t_closed : every (GhostNGram.checkLocal c4984M c4984S 2) c4984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106895646) c4984tl c4984tr (by decide +kernel) c4984tl_closed c4984tr_closed
noncomputable def c4984 : VerifiedNonhalting4 := ⟨c4984M,
  GhostNGram.check_neverHalts c4984M c4984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4984t_closed)⟩
noncomputable def c4985M : Machine 4 := unpackMachine4 6168643577
noncomputable def c4985tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x320101d8f8d73600766755cd8000e9cbe3d00006a4f89c00000000600000006f89c0001193e270ecb0009ca8
noncomputable def c4985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x37c4e0800046443820001a910e080760139d5900019d48804003c6b9d31000faae74c40000064382
noncomputable def c4985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65217025) c4985tll c4985tlr
noncomputable def c4985trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf9d49e4c0038003793000ef8c9e4d9650000483000197c6478000573a91e000e9cebac8ecb000050f
noncomputable def c4985trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fa04e5facecb65f1acb3b2d5ceab2c003c64f64701d8f8cacfc0766752b3f000e01bd91c003ea4f647
noncomputable def c4985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675398975) c4985trl c4985trr
noncomputable def c4985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77534082) c4985tl c4985tr
noncomputable def c4985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xae75aae635c8139ceaaf8d73a93e32cbe29cbf527c64f00de00240018000), (unpackWindows 4 3 5 0x3b2c03b00038000), c4985t⟩
theorem c4985tll_closed : every (GhostNGram.checkLocal c4985M c4985S 2) c4985tll.values = true := by
  decide +kernel
theorem c4985tlr_closed : every (GhostNGram.checkLocal c4985M c4985S 2) c4985tlr.values = true := by
  decide +kernel
theorem c4985tl_closed : every (GhostNGram.checkLocal c4985M c4985S 2) c4985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65217025) c4985tll c4985tlr (by decide +kernel) c4985tll_closed c4985tlr_closed
theorem c4985trl_closed : every (GhostNGram.checkLocal c4985M c4985S 2) c4985trl.values = true := by
  decide +kernel
theorem c4985trr_closed : every (GhostNGram.checkLocal c4985M c4985S 2) c4985trr.values = true := by
  decide +kernel
theorem c4985tr_closed : every (GhostNGram.checkLocal c4985M c4985S 2) c4985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675398975) c4985trl c4985trr (by decide +kernel) c4985trl_closed c4985trr_closed
theorem c4985t_closed : every (GhostNGram.checkLocal c4985M c4985S 2) c4985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77534082) c4985tl c4985tr (by decide +kernel) c4985tl_closed c4985tr_closed
noncomputable def c4985 : VerifiedNonhalting4 := ⟨c4985M,
  GhostNGram.check_neverHalts c4985M c4985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4985t_closed)⟩
noncomputable def c4986M : Machine 4 := unpackMachine4 6171843577
noncomputable def c4986tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c304ffc0ff33fcfff0cfc03f30fc0fc003003c30f0cfc3cfc
noncomputable def c4986tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2fcc83f23fcb332f0c8332c0c8fc1ff0403230c8f32
noncomputable def c4986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c4986tll c4986tlr
noncomputable def c4986trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf33fccfc3300ccc330cccfce0f3b3ce3c3bc0e0c3b30efc3bfce
noncomputable def c4986trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c4986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4986trl c4986trr
noncomputable def c4986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4986tl c4986tr
noncomputable def c4986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4986t⟩
theorem c4986tll_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986tll.values = true := by
  decide +kernel
theorem c4986tlr_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986tlr.values = true := by
  decide +kernel
theorem c4986tl_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c4986tll c4986tlr (by decide +kernel) c4986tll_closed c4986tlr_closed
theorem c4986trl_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986trl.values = true := by
  decide +kernel
theorem c4986trr_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986trr.values = true := by
  decide +kernel
theorem c4986tr_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4986trl c4986trr (by decide +kernel) c4986trl_closed c4986trr_closed
theorem c4986t_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4986tl c4986tr (by decide +kernel) c4986tl_closed c4986tr_closed
noncomputable def c4986 : VerifiedNonhalting4 := ⟨c4986M,
  GhostNGram.check_neverHalts c4986M c4986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4986t_closed)⟩
noncomputable def c4987M : Machine 4 := unpackMachine4 6175043577
noncomputable def c4987tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xeb2ca00009cd83b2ca00009cd8b32ca00009cd8000009246f89c0000000000180000007c649180000000006f89c01d9600009ca8
noncomputable def c4987tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3f7ac0272f8f401fac0272f8f455bac0272f8f4000ec0272f8f4b32cacbe35cd8eb2cacbe35cd8000070272f8f4b2acc0272f8f4
noncomputable def c4987tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1041009003945176) c4987tllll c4987tlllr
noncomputable def c4987tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1d967c6b9d29b759600139d29ef59600139d295599600139d29000008c92320101d9600139d293f59600139d29ef7ac8d72f8f43f7ac8d72f8f4b77ac8d72f8f401fac8d72f8f4ef7ac0272f8f4000ec8d72f8f4b2acc8d72f8f455bac8d72f8f40000000003201
noncomputable def c4987tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3227805402986740) c4987tlll c4987tllr
noncomputable def c4987tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3f7bd4e5f1eb201fbd4e5f1eb255bbd4e5f1eb2000fd4e5f1eb2000074e5f1eb2659564e5f1eb2b2add4e5f1eb20000048df138200000924643820000000df1382000ec00139d593f5967c6b9d29b75967c6b9d29ef5967c6b9d290000000064382000004e5f191e
noncomputable def c4987tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3f7ac0273aeda01fac0273aeda55bac0273aeda000ec0273aedaef7bdae5f1eb2000070273aeb2b2acc0273aeda3f7bdae5f1eb201fbdae5f1eb255bbdae5f1eb2000fdae5f1eb2ef7bd4e5f1eb200007ae5f1eb265956ae5f1eb2b2addae5f1eb2b77bdae5f1eb2
noncomputable def c4987tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3227879691198130) c4987tlrl c4987tlrr
noncomputable def c4987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1505877750947113) c4987tll c4987tlr
noncomputable def c4987trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xef7ac8d73aeda3f7ac8d73aedab77ac8d73aeda01fac8d73aedaef7ac0273aeda000ec8d73aedab2acc8d73aeda55bac8d73aeda
noncomputable def c4987trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xeb2ca00000b27000078c923793b32ca00000b2701d967c64950f659560000048300000cbe3248301d960000050f0000700003793
noncomputable def c4987trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1041005583271043) c4987trlll c4987trllr
noncomputable def c4987trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x659560272f647000070006f647000079246f647b77ac7c6b9b3f55bac7c6b9b3f3f7ac7c6b9b3fef7ac7c6b9b3fef7ac00139b3f3f7ac00139b3fb77ac00139b3f01fac00139b3f000ec00003b3f000ec8c923b3fb2acc00139b3f55bac00139b3f01fac7c6b9b3f
noncomputable def c4987trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1041009003932455) c4987trll c4987trlr
noncomputable def c4987trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x5599600009567659564e5f1acbeb2ca4e5f1b57b77bd8d72f64755bbd8d72f6473f7bd8d72f647ef7bd8d72f647b2add8d72f647ef7bd0272f647000fd8d72f6473f7bd0272f647b2add0272f64701fbd0272f64755bbd0272f647b77bd0272f64701fbd8d72f647
noncomputable def c4987trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xef59d7c6b97eb3f59d7c6b97ebb759d7c6b97eb01d9d7c6b97ebb759d001397ebef59d001397eb5599d7c6b97eb5599d001397eb000fd001397eb01d9d001397ebb7596cbe35567b759600009567ef596000095673f596cbe35567ef596cbe355673f59d001397eb
noncomputable def c4987trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1114449524069735) c4987trrl c4987trrr
noncomputable def c4987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1086667814471) c4987trl c4987trr
noncomputable def c4987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3227805403033306) c4987tl c4987tr
noncomputable def c4987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x7c6b900139cbe35cbe324e5f18d72f0272f9246f0006f7c649000098c9230000300000), (unpackWindows 25 4 5 0xef7bdb77bd3f7bd55bbd01fbdb2add000fdef596b75963f5965599601d9665956ef7acb77ac3f7ac55bac01facb2acc000eceb2cab32ca3b2ca0000700000), c4987t⟩
theorem c4987tllll_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tllll.values = true := by
  decide +kernel
theorem c4987tlllr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tlllr.values = true := by
  decide +kernel
theorem c4987tlll_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041009003945176) c4987tllll c4987tlllr (by decide +kernel) c4987tllll_closed c4987tlllr_closed
theorem c4987tllr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tllr.values = true := by
  decide +kernel
theorem c4987tll_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3227805402986740) c4987tlll c4987tllr (by decide +kernel) c4987tlll_closed c4987tllr_closed
theorem c4987tlrl_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tlrl.values = true := by
  decide +kernel
theorem c4987tlrr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tlrr.values = true := by
  decide +kernel
theorem c4987tlr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3227879691198130) c4987tlrl c4987tlrr (by decide +kernel) c4987tlrl_closed c4987tlrr_closed
theorem c4987tl_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1505877750947113) c4987tll c4987tlr (by decide +kernel) c4987tll_closed c4987tlr_closed
theorem c4987trlll_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trlll.values = true := by
  decide +kernel
theorem c4987trllr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trllr.values = true := by
  decide +kernel
theorem c4987trll_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041005583271043) c4987trlll c4987trllr (by decide +kernel) c4987trlll_closed c4987trllr_closed
theorem c4987trlr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trlr.values = true := by
  decide +kernel
theorem c4987trl_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041009003932455) c4987trll c4987trlr (by decide +kernel) c4987trll_closed c4987trlr_closed
theorem c4987trrl_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trrl.values = true := by
  decide +kernel
theorem c4987trrr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trrr.values = true := by
  decide +kernel
theorem c4987trr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1114449524069735) c4987trrl c4987trrr (by decide +kernel) c4987trrl_closed c4987trrr_closed
theorem c4987tr_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1086667814471) c4987trl c4987trr (by decide +kernel) c4987trl_closed c4987trr_closed
theorem c4987t_closed : every (GhostNGram.checkLocal c4987M c4987S 3) c4987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3227805403033306) c4987tl c4987tr (by decide +kernel) c4987tl_closed c4987tr_closed
noncomputable def c4987 : VerifiedNonhalting4 := ⟨c4987M,
  GhostNGram.check_neverHalts c4987M c4987S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4987t_closed)⟩
noncomputable def c4988M : Machine 4 := unpackMachine4 6181443577
noncomputable def c4988tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff3c3fc0cff333fc00ff303fc000c000f0c03c0c3fc
noncomputable def c4988tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0304fffcffff000c1f3ff03ffc03ff30ffc33ff33ffc
noncomputable def c4988tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c4988tlll c4988tllr
noncomputable def c4988tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccbc33203ccb0f3200ccb0332c0f04c3c1f0f04c332
noncomputable def c4988tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc8cff2f3fc83ff2ffcc80ff20fccb3f323fccb0ff2
noncomputable def c4988tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c4988tlrl c4988tlrr
noncomputable def c4988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c4988tll c4988tlr
noncomputable def c4988trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3ffe3fffbfffe33ffbcffefffc80ffec3ff83ffe
noncomputable def c4988trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3ff33ffcffff33cfcff3f3cc3cc33f3ccfcc3ff3
noncomputable def c4988trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c4988trll c4988trlr
noncomputable def c4988trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cc3cff0f3c33cff033c03cf0033f00cf3033f03cf
noncomputable def c4988trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c4988trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c4988trrl c4988trrr
noncomputable def c4988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c4988trl c4988trr
noncomputable def c4988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c4988tl c4988tr
noncomputable def c4988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4988t⟩
theorem c4988tlll_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tlll.values = true := by
  decide +kernel
theorem c4988tllr_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tllr.values = true := by
  decide +kernel
theorem c4988tll_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c4988tlll c4988tllr (by decide +kernel) c4988tlll_closed c4988tllr_closed
theorem c4988tlrl_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tlrl.values = true := by
  decide +kernel
theorem c4988tlrr_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tlrr.values = true := by
  decide +kernel
theorem c4988tlr_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c4988tlrl c4988tlrr (by decide +kernel) c4988tlrl_closed c4988tlrr_closed
theorem c4988tl_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c4988tll c4988tlr (by decide +kernel) c4988tll_closed c4988tlr_closed
theorem c4988trll_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988trll.values = true := by
  decide +kernel
theorem c4988trlr_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988trlr.values = true := by
  decide +kernel
theorem c4988trl_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c4988trll c4988trlr (by decide +kernel) c4988trll_closed c4988trlr_closed
theorem c4988trrl_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988trrl.values = true := by
  decide +kernel
theorem c4988trrr_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988trrr.values = true := by
  decide +kernel
theorem c4988trr_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c4988trrl c4988trrr (by decide +kernel) c4988trrl_closed c4988trrr_closed
theorem c4988tr_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c4988trl c4988trr (by decide +kernel) c4988trl_closed c4988trr_closed
theorem c4988t_closed : every (GhostNGram.checkLocal c4988M c4988S 2) c4988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c4988tl c4988tr (by decide +kernel) c4988tl_closed c4988tr_closed
noncomputable def c4988 : VerifiedNonhalting4 := ⟨c4988M,
  GhostNGram.check_neverHalts c4988M c4988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4988t_closed)⟩
noncomputable def c4989M : Machine 4 := unpackMachine4 6187843577
noncomputable def c4989tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc3ff303fc30ff3c3fc3c3f3f0fc000c000f0c03c003fc
noncomputable def c4989tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c1f0f0700c100f0703c13fff3fffcf3ff03ffccfff000c1
noncomputable def c4989tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c4989tlll c4989tllr
noncomputable def c4989tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f323fcc8cf32f3cc83f32f0cc80f3200ccb033230ccb0f32
noncomputable def c4989tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f8fff2fffcbf03ef3fc83ff203fcb0ff233fcb3ff2
noncomputable def c4989tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c4989tlrl c4989tlrr
noncomputable def c4989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c4989tll c4989tlr
noncomputable def c4989trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffe3fff8cffef3ff83ffefcff80ffe0cffb33fe3cffb0ffe
noncomputable def c4989trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff33ffccf3f3fcfcc3ff3cc3cc33f3000cff0330c3cf33f3
noncomputable def c4989trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c4989trll c4989trlr
noncomputable def c4989trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cf0cf3c03cfc0f3cc3cfc033cc0cf0003f000f0033fc0cf
noncomputable def c4989trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3cf3ff3cf03f3fcfcf
noncomputable def c4989trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209871) c4989trrl c4989trrr
noncomputable def c4989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c4989trl c4989trr
noncomputable def c4989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c4989tl c4989tr
noncomputable def c4989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4989t⟩
theorem c4989tlll_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tlll.values = true := by
  decide +kernel
theorem c4989tllr_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tllr.values = true := by
  decide +kernel
theorem c4989tll_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c4989tlll c4989tllr (by decide +kernel) c4989tlll_closed c4989tllr_closed
theorem c4989tlrl_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tlrl.values = true := by
  decide +kernel
theorem c4989tlrr_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tlrr.values = true := by
  decide +kernel
theorem c4989tlr_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c4989tlrl c4989tlrr (by decide +kernel) c4989tlrl_closed c4989tlrr_closed
theorem c4989tl_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c4989tll c4989tlr (by decide +kernel) c4989tll_closed c4989tlr_closed
theorem c4989trll_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989trll.values = true := by
  decide +kernel
theorem c4989trlr_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989trlr.values = true := by
  decide +kernel
theorem c4989trl_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c4989trll c4989trlr (by decide +kernel) c4989trll_closed c4989trlr_closed
theorem c4989trrl_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989trrl.values = true := by
  decide +kernel
theorem c4989trrr_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989trrr.values = true := by
  decide +kernel
theorem c4989trr_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209871) c4989trrl c4989trrr (by decide +kernel) c4989trrl_closed c4989trrr_closed
theorem c4989tr_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c4989trl c4989trr (by decide +kernel) c4989trl_closed c4989trr_closed
theorem c4989t_closed : every (GhostNGram.checkLocal c4989M c4989S 2) c4989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c4989tl c4989tr (by decide +kernel) c4989tl_closed c4989tr_closed
noncomputable def c4989 : VerifiedNonhalting4 := ⟨c4989M,
  GhostNGram.check_neverHalts c4989M c4989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4989t_closed)⟩
noncomputable def c4990M : Machine 4 := unpackMachine4 6191043577
noncomputable def c4990tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07ffc03070c10ff33fc00c00f0c3c0ffc
noncomputable def c4990tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f23fcbff23ccbf32ff04332ccc83f2
noncomputable def c4990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c4990tll c4990tlr
noncomputable def c4990trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc03333cfcf3cff8ffe3cfbf3e0ffbffe
noncomputable def c4990trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf003f00f033fccf
noncomputable def c4990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c4990trl c4990trr
noncomputable def c4990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c4990tl c4990tr
noncomputable def c4990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4990t⟩
theorem c4990tll_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990tll.values = true := by
  decide +kernel
theorem c4990tlr_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990tlr.values = true := by
  decide +kernel
theorem c4990tl_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c4990tll c4990tlr (by decide +kernel) c4990tll_closed c4990tlr_closed
theorem c4990trl_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990trl.values = true := by
  decide +kernel
theorem c4990trr_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990trr.values = true := by
  decide +kernel
theorem c4990tr_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c4990trl c4990trr (by decide +kernel) c4990trl_closed c4990trr_closed
theorem c4990t_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c4990tl c4990tr (by decide +kernel) c4990tl_closed c4990tr_closed
noncomputable def c4990 : VerifiedNonhalting4 := ⟨c4990M,
  GhostNGram.check_neverHalts c4990M c4990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4990t_closed)⟩
noncomputable def c4991M : Machine 4 := unpackMachine4 6197443577
noncomputable def c4991tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xec0272f8f4a32ca00009cd8eb2ca00009cd8000070272f8f4000008cc6f89c01d9600009ca8000000000018000000cbe33180000000006f89c3b2ca00009cd8
noncomputable def c4991tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x5519600139d290000000003201000007c66320101d9600139d29a77ac0272f8f401fac0272f8f4553ac0272f8f43f7ac0272f8f4ef7ac0272f8f4
noncomputable def c4991tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3143005568694516) c4991tlll c4991tllr
noncomputable def c4991tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x659544e5f1eb20000098df1382000004e5f199e000074e5f1eb20000000064382000008cc64382a759600139d29ef59600139d29000ec00139d590000000df1382
noncomputable def c4991tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb2a8c0273aedaef7bd4e5f1eb2000070273aeb2000ec0273aeda3f7bd4e5f1eb2b2a9d4e5f1eb201fbd4e5f1eb2553bd4e5f1eb2a77bd4e5f1eb2
noncomputable def c4991tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1087941582514) c4991tlrl c4991tlrr
noncomputable def c4991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1114449525316905) c4991tll c4991tlr
noncomputable def c4991trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x77c66379301d960000050f01d96cbe3350f0000700003793ef7ac0273aeda3b2ca00000483553ac0273aeda3f7ac0273aedaa77ac0273aeda6595600000483
noncomputable def c4991trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xef7ac00139b3f553ac00139b3f3f7ac00139b3fa77ac00139b3fb2a8c00139b3feb2ca00000b27000ec00003b3f000ec7c663b3f01fac00139b3f
noncomputable def c4991trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2870592931892007) c4991trll c4991trlr
noncomputable def c4991trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3b2ca4e5f1a4f3f7bd0272f647a77bd0272f647ef7bd0272f647b2a9d0272f64701fbd0272f647000078cc6f647659540272f647000fd0272f647553bd0272f647
noncomputable def c4991trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xef59d001397eb5519d001397eb3f59d001397eba759d001397eb000fd001397eb3f59600009567a759600009567ef5960000956701d9d001397eb
noncomputable def c4991trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1497079570535783) c4991trrl c4991trrr
noncomputable def c4991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30065227335) c4991trl c4991trr
noncomputable def c4991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34823635971802) c4991tl c4991tr
noncomputable def c4991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x139cbe334e5f10272f8cc6f0006f000097c6630000300000), (unpackWindows 25 4 5 0xef7bda77bd3f7bd553bd01fbdb2a9d000fdef596a75963f5965519601d9665954ef7aca77ac3f7ac553ac01facb2a8c000eceb2caa32ca3b2ca0000700000), c4991t⟩
theorem c4991tlll_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tlll.values = true := by
  decide +kernel
theorem c4991tllr_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tllr.values = true := by
  decide +kernel
theorem c4991tll_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3143005568694516) c4991tlll c4991tllr (by decide +kernel) c4991tlll_closed c4991tllr_closed
theorem c4991tlrl_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tlrl.values = true := by
  decide +kernel
theorem c4991tlrr_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tlrr.values = true := by
  decide +kernel
theorem c4991tlr_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1087941582514) c4991tlrl c4991tlrr (by decide +kernel) c4991tlrl_closed c4991tlrr_closed
theorem c4991tl_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1114449525316905) c4991tll c4991tlr (by decide +kernel) c4991tll_closed c4991tlr_closed
theorem c4991trll_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991trll.values = true := by
  decide +kernel
theorem c4991trlr_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991trlr.values = true := by
  decide +kernel
theorem c4991trl_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2870592931892007) c4991trll c4991trlr (by decide +kernel) c4991trll_closed c4991trlr_closed
theorem c4991trrl_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991trrl.values = true := by
  decide +kernel
theorem c4991trrr_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991trrr.values = true := by
  decide +kernel
theorem c4991trr_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1497079570535783) c4991trrl c4991trrr (by decide +kernel) c4991trrl_closed c4991trrr_closed
theorem c4991tr_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30065227335) c4991trl c4991trr (by decide +kernel) c4991trl_closed c4991trr_closed
theorem c4991t_closed : every (GhostNGram.checkLocal c4991M c4991S 3) c4991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34823635971802) c4991tl c4991tr (by decide +kernel) c4991tl_closed c4991tr_closed
noncomputable def c4991 : VerifiedNonhalting4 := ⟨c4991M,
  GhostNGram.check_neverHalts c4991M c4991S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4991t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
