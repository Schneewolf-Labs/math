import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c989M : Machine 4 := unpackMachine4 4288239437
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x328100243551f900095d547e4019eabaaf40067806abd0049e01aaf40127aaeabd0000c3551e50cc8000048c000c000de51904800018000000000600cf48000180019e00012300035d54794
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aeaa4b000c01a98fc066006aa430198000e0a80002a853020000aa664680002aeaa1b0025755d4f40090d5753d000d755d4f40030d54cb1019e000d494cc80003525000c355d4f40000065302
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97862273) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaae355eeaa0d5455d401a80018000), (unpackWindows 6 3 5 0x91990019e03300030000), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97862273) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 4352239437
noncomputable def c990tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30003794019e0001230cc9000048c93240001231924800018000000000602494800018033d20000601924800048c
noncomputable def c990tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b801ab78006e006ade064b801ab7824cb0d5b7d4b324000d31000b0d5b7d4332c356df52ccb0d5b7d4
noncomputable def c990tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089289459880) c990tlll c990tllr
noncomputable def c990tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb324000d494cc900035259324000d4959248003525059e01a93b1967806a4ec0000000ca040678003525
noncomputable def c990tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x932c356ebc400b0d5baf1332c356ebc64c90d5baf1659e01c54940030d5baf13324356ebc6cc90d5baf1
noncomputable def c990tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96503010597) c990tlrl c990tlrr
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1747515256288) c990tll c990tlr
noncomputable def c990trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x332435638c9966007192a000c35638c9926000392a00000194c080002b75b1a0198000e4a8166007192a
noncomputable def c990trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x598add6d280662b75b4a6498add6d2a4cb0d58e32b32435638c800b0d58e32332c35638caccb0d58e32
noncomputable def c990trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527870684722) c990trll c990trlr
noncomputable def c990trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb32401a989ccc9006a627932401a989c1662b75b5a0000add6d680662b75b5a6498add6d699662b75b5a
noncomputable def c990trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x659801ab12d926006ac4b059801ab12eccb0e2a63f002c38a98fcccb0e2a63f932c38a98fc066006ac4b
noncomputable def c990trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805742143) c990trrl c990trrr
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1745412905802) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3078163380977) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd5b00e201a80018000), (unpackWindows 17 3 5 0x5996932c665800b59929324664996782cf019ecb30166324c0198c9240030000), c990t⟩
theorem c990tlll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlll.values = true := by
  decide +kernel
theorem c990tllr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tllr.values = true := by
  decide +kernel
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089289459880) c990tlll c990tllr (by decide +kernel) c990tlll_closed c990tllr_closed
theorem c990tlrl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlrl.values = true := by
  decide +kernel
theorem c990tlrr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlrr.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96503010597) c990tlrl c990tlrr (by decide +kernel) c990tlrl_closed c990tlrr_closed
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1747515256288) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trll.values = true := by
  decide +kernel
theorem c990trlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trlr.values = true := by
  decide +kernel
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527870684722) c990trll c990trlr (by decide +kernel) c990trll_closed c990trlr_closed
theorem c990trrl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trrl.values = true := by
  decide +kernel
theorem c990trrr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trrr.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805742143) c990trrl c990trrr (by decide +kernel) c990trrl_closed c990trrr_closed
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1745412905802) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3078163380977) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 4416239437
noncomputable def c991tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0c3cf0f3ff00fc0ff000f0cf0fcc00f00cc003030c3c303cc3cf0
noncomputable def c991tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdcfc40cdc3c7ffc03c43f1cff3cfc0ff30fcfcf00fc33f0ffc
noncomputable def c991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c991tll c991tlr
noncomputable def c991trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2cf08fc2c30b30203083c2c00bfcd000b3cdf3343cd3f34302
noncomputable def c991trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03f00f303c30ffc0f3033c0fc03c00cc030c0c00f
noncomputable def c991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c991trl c991trr
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tll_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tll.values = true := by
  decide +kernel
theorem c991tlr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tlr.values = true := by
  decide +kernel
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c991tll c991tlr (by decide +kernel) c991tll_closed c991tlr_closed
theorem c991trl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991trl.values = true := by
  decide +kernel
theorem c991trr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991trr.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c991trl c991trr (by decide +kernel) c991trl_closed c991trr_closed
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 4544239437
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ffc03c70f10ff33fcc3f0cfcf3f0ffc
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c2cf34fcd3337ccd0f37fcd
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cf33ff08333cccff33
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 4672239437
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23337ccd03340f1c3c70cd03f303c30f3c3000c0c3000f30fc
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cf33fccf30f0cccfc2ff083c2330bcc2cf0b333
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 4736239437
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2f337002c3370f10334ccdc3f0c3c03f3c3000c0c3000f00f1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03ccf3f3cc30f3ccc333ccccfc20f0b3c2ff0bf33
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 4864239437
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xe3d39000038a80000600d57db00000600003794019920000048c649920000048c33d39000038a893249000001807b2490000048c019e900000180000000000018064929000001803324900000180000cf0000048c
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xe3f8f00d574ec00000000032817f1e90006acdc000cf00d574ec33f8f00d574ec019fc1aafb7d47f1fc1aafb7d4e3d92000034c4e3d9200d57db033d92000034c4000061aafb7d4019e90006acdc
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 912122218642864) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xcc0000392a7b24c0000392a7f1e90007156500000000653020000055f75302019ec1aafbac97f1ec1aafbac901992000035257b24900003525000cf000035256499200003525019e900071565
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xcc0006abcb7b24c0006abcb33f8f00e2a627e3f8f00e2a627000060006a63f33d920006a627e3d920006a62733f8f55f75e327f1ec0007192a000cf55f75e32e3f8f55f75e32000cf00e2a627
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28501403441450) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 447724185) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1aafb00d57000710006a0000300000), (unpackWindows 18 4 5 0x7f1fc019fc64992e3d9233d9201992e3f8f33f8f000cf7b24c7f1ec019ec000cc7b2497f1e9019e90000600000), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 3) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 3) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 3) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 912122218642864) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 3) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 3) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 3) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28501403441450) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 3) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 447724185) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 4928239437
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcca0d577ec651e01ab37000a0d577eca324000d3100030003794a3f2000e2a0147806acdc33240001231924800048c019e0001230cf48000180000000006024948000180649200006024c9000048c
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3328355f6c64ca0d57db1a324355f6c4cc90d57db19324355f6c400a0d57db1a324000d494cc900035259324000d4959248003525a328355dfb00000003281019e000d4940030d57db1
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2528139114476) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xabee9480662afba520518abee9280662afba4a6498abee9299462afba4a051801c64a8066000392a6498000e4a80000065302051e01c559594780715650000abee869946007192a
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x51801aaf2d946006abcb019801aaf2e4ca0e2a63fa32838a98fd926006abcb002838a98fe8c9006a627000c01a98fccc9006a6270518abee9499462afba52932401a989ccca0e2a63f
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728232536658) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803017022897) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd5700e201a80018000), (unpackWindows 17 3 5 0x51949328665000a519293246649947828f019eca30146324c0198c9240030000), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2528139114476) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728232536658) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803017022897) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 4992239437
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c003f0003c0c0f0033c0c3c033f0000c030303c0c03ff0
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c03c200ccc0f3303f3400c20033430cd00f340cc2
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 5056239437
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xce9000362d000c000e250000000328101a2000d8b4068800058c00000000600d15800018074960000600ce9000058c
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67006cacb0000cadea6c0030d95bbb000c01b1d1c0005ea9483019c000e4c80002529483000154a520c00056f5483
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x32b7adea36540365ea9aa5294a40018000), (unpackWindows 5 3 5 0x19d201a203380030000), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 5184239437
noncomputable def c999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c003f0003cc00f0303cfc0c000f0000c030303c0c300f0
noncomputable def c999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f10033700f100fc703f1c0ff0c3fc0c3f330fc00ff000f1
noncomputable def c999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c999tll c999tlr
noncomputable def c999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc2cff080fc2c3f08cfc200f0b03c20c33730cd3c334c3c2
noncomputable def c999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3f030f30c3c330fc030cc0c3c0c0cc3030030c030f
noncomputable def c999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c999trl c999trr
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c999t⟩
theorem c999tll_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tll.values = true := by
  decide +kernel
theorem c999tlr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tlr.values = true := by
  decide +kernel
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c999tll c999tlr (by decide +kernel) c999tll_closed c999tlr_closed
theorem c999trl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trl.values = true := by
  decide +kernel
theorem c999trr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trr.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c999trl c999trr (by decide +kernel) c999trl_closed c999trr_closed
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 5504239437
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff00fc3cf3f3c33f0c3cf3c3ff03cc0030f0c0330fcc3c3c
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0f0c0c3c30f3c30f08fcdff34ccd03c40cdf334303
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 5568239437
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c03cf00fcc0ff300c3c0fc300ccc0f030000c030300f0c0f330
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf03f3c0f0f0033c0ccf0003c0c0f03ff00cfc0f3f03ffc00c3c
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf340fcd033343ccd00f3400f1003340331033f00c3103cc430cd
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c0cc300f0c0fc300c0c0f03003080cc200f0800c3
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 6144239437
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc00f000c3c30fcc3cf0
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fcf0f0f3cfcf0cfc
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1002tll c1002tlr
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c3f303cf0f3cfcc3c23f37fcdf3340f10fc4ccd0f34333
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 6272239437
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33343c203cc0fc00c3c3030f00f1
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 7680239437
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3c3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c33cd0ff3403c2003c430cd0fcf000fc033f03ccd
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 9024239437
noncomputable def c1005tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c1005tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c1005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1005tll c1005tlr
noncomputable def c1005trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f340cd3337ccd0034c0d00c40f10fc7c0d
noncomputable def c1005trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f03083c2000cc0f
noncomputable def c1005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1005trl c1005trr
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005tll_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tll.values = true := by
  decide +kernel
theorem c1005tlr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tlr.values = true := by
  decide +kernel
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1005tll c1005tlr (by decide +kernel) c1005tll_closed c1005tlr_closed
theorem c1005trl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trl.values = true := by
  decide +kernel
theorem c1005trr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trr.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1005trl c1005trr (by decide +kernel) c1005trl_closed c1005trr_closed
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 9088239437
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1006tll c1006tlr
noncomputable def c1006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd3037c0d03c43f100340cd
noncomputable def c1006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f03083c2000cc0f
noncomputable def c1006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1006trl c1006trr
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006trl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trl.values = true := by
  decide +kernel
theorem c1006trr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trr.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1006trl c1006trr (by decide +kernel) c1006trl_closed c1006trr_closed
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 9152239437
noncomputable def c1007tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff033c3cf00fc0f30fcc3c3000c0c300cc00f0
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1007tll c1007tlr
noncomputable def c1007trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff34ccdf3343cd3037c0d03c43f100340cd
noncomputable def c1007trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f000c3030c080c20f0800f
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1007t⟩
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tll.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tlr.values = true := by
  decide +kernel
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007trl.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007trr.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 9216239437
noncomputable def c1008tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1008tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1008tll c1008tlr
noncomputable def c1008trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083cd3f37fcd0334ccd0034c0df037ccd
noncomputable def c1008trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c30f3c3ff0f003cc0f0c0c0c30f0fc0f
noncomputable def c1008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1008trl c1008trr
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008tll_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tll.values = true := by
  decide +kernel
theorem c1008tlr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tlr.values = true := by
  decide +kernel
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1008tll c1008tlr (by decide +kernel) c1008tll_closed c1008tlr_closed
theorem c1008trl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008trl.values = true := by
  decide +kernel
theorem c1008trr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008trr.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1008trl c1008trr (by decide +kernel) c1008trl_closed c1008trr_closed
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 9344239437
noncomputable def c1009tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1009tll c1009tlr
noncomputable def c1009trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cd03c400d3034ccd
noncomputable def c1009trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0f080030c0cc0f
noncomputable def c1009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1009trl c1009trr
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tll.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tlr.values = true := by
  decide +kernel
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009trl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009trl.values = true := by
  decide +kernel
theorem c1009trr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009trr.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1009trl c1009trr (by decide +kernel) c1009trl_closed c1009trr_closed
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 9408239437
noncomputable def c1010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1010tll c1010tlr
noncomputable def c1010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cd03c400d3034ccd
noncomputable def c1010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0f080030c0cc0f
noncomputable def c1010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1010trl c1010trr
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1010t⟩
theorem c1010tll_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tll.values = true := by
  decide +kernel
theorem c1010tlr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tlr.values = true := by
  decide +kernel
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1010tll c1010tlr (by decide +kernel) c1010tll_closed c1010tlr_closed
theorem c1010trl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trl.values = true := by
  decide +kernel
theorem c1010trr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trr.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1010trl c1010trr (by decide +kernel) c1010trl_closed c1010trr_closed
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 9472239437
noncomputable def c1011tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c1011tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1011tll c1011tlr
noncomputable def c1011trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cd03c400d3034ccd
noncomputable def c1011trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f03083c2000cc0f
noncomputable def c1011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1011trl c1011trr
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tll_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tll.values = true := by
  decide +kernel
theorem c1011tlr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tlr.values = true := by
  decide +kernel
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1011tll c1011tlr (by decide +kernel) c1011tll_closed c1011tlr_closed
theorem c1011trl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011trl.values = true := by
  decide +kernel
theorem c1011trr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011trr.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1011trl c1011trr (by decide +kernel) c1011trl_closed c1011trr_closed
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 9536239437
noncomputable def c1012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1012tll c1012tlr
noncomputable def c1012trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cd03c400d3034ccd
noncomputable def c1012trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0f080030c0cc0f
noncomputable def c1012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1012trl c1012trr
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tll_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tll.values = true := by
  decide +kernel
theorem c1012tlr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tlr.values = true := by
  decide +kernel
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1012tll c1012tlr (by decide +kernel) c1012tll_closed c1012tlr_closed
theorem c1012trl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012trl.values = true := by
  decide +kernel
theorem c1012trr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012trr.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1012trl c1012trr (by decide +kernel) c1012trl_closed c1012trr_closed
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 9664239437
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cd03c400d3034ccd
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0f080330cccc0f
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 9856239437
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf003c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3c3400d00c40f130343fc3ff0cfcfcf00fcf3f3ffc
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333cccc330f08033f0ccfcdff37ccd0334ccd0f340c2
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf0c3cf0ffc3c00f303cff333cfcf3ffcfc0f
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 9984239437
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd3037c0d03c43f100340cd
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0ccc00f03083c200ccc0f
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 10048239437
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cd03c400d3034ccd
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0f080330cccc0f
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 10112239437
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cd03c400d3034ccd
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0f080330cccc0f
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 10176239437
noncomputable def c1018tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1018tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1018tll c1018tlr
noncomputable def c1018trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3083cd3f37fcd0334ccd0034c0df037ccd
noncomputable def c1018trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0fcc00f00cc33303ccc0f
noncomputable def c1018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1018trl c1018trr
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tll_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tll.values = true := by
  decide +kernel
theorem c1018tlr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tlr.values = true := by
  decide +kernel
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1018tll c1018tlr (by decide +kernel) c1018tll_closed c1018tlr_closed
theorem c1018trl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trl.values = true := by
  decide +kernel
theorem c1018trr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trr.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1018trl c1018trr (by decide +kernel) c1018trl_closed c1018trr_closed
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 10240239437
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0fcf0f3f03ffc0303c03cc0f0f0000c0f03000cc0fcf0
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0c0200f08030f0c33433cd033f000f1033c43fcd
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 11584239437
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30f0f08fcdff34ccdfff00f1f334003
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 11712239437
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf00fc3f3000c3c300cc00f0
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fcf0f0f3cfcf0cfc
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1021tll c1021tlr
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f000c00ff03c302ff34002f3340f10fc4ccd3f343c2
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 11904239437
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3f3c03f3cfcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3ffcd0f0bccd03c4ccd3f34003
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 11968239437
noncomputable def c1023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c30f3c3c0cf3f3c
noncomputable def c1023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1023tll c1023tlr
noncomputable def c1023trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f340cdfff003103c4ccd
noncomputable def c1023trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0f080030c0cc0f
noncomputable def c1023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1023trl c1023trr
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023tll_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tll.values = true := by
  decide +kernel
theorem c1023tlr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tlr.values = true := by
  decide +kernel
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1023tll c1023tlr (by decide +kernel) c1023tll_closed c1023tlr_closed
theorem c1023trl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023trl.values = true := by
  decide +kernel
theorem c1023trr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023trr.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1023trl c1023trr (by decide +kernel) c1023trl_closed c1023trr_closed
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 12032239437
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30f0f0bfcd000bccd03c4ccd3f34003
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 12544239437
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30f0f08fcdff34ccd03c43f1f334033
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 12608239437
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3f3c03f3cfcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3ffcd0f0bccd03c4ccd3f34033
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 12672239437
noncomputable def c1027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c30f3c3c0cf3f3c
noncomputable def c1027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1027tll c1027tlr
noncomputable def c1027trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20f34fcdff34ccdfff00f10337ccd
noncomputable def c1027trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f00cc333003fc0f
noncomputable def c1027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1027trl c1027trr
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tll_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tll.values = true := by
  decide +kernel
theorem c1027tlr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tlr.values = true := by
  decide +kernel
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1027tll c1027tlr (by decide +kernel) c1027tll_closed c1027tlr_closed
theorem c1027trl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027trl.values = true := by
  decide +kernel
theorem c1027trr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027trr.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1027trl c1027trr (by decide +kernel) c1027trl_closed c1027trr_closed
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 14144239437
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0c3cf0f0cfc3fc3cf00fc00f000c3c3033c3ff0
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc303ff343c20cffccd0f343f1fff00f13334fcd
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 14272239437
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0c3cf0f0cfcffc3cf03fc3c3000c0c3033c003c
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0c0c20f0833f3f37ccd0f340cdfff00f13337fcd
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 14464239437
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfcfcf3c3c3cf00fcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc303ff343c20cffccd0f340f13ff3ffc3334fcd
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 14528239437
noncomputable def c1031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c1031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c1031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1031tll c1031tlr
noncomputable def c1031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd33340310ff0ffcfff00f1
noncomputable def c1031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc3c23f37fcd0308303
noncomputable def c1031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1031trl c1031trr
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031tll_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tll.values = true := by
  decide +kernel
theorem c1031tlr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tlr.values = true := by
  decide +kernel
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1031tll c1031tlr (by decide +kernel) c1031tll_closed c1031tlr_closed
theorem c1031trl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031trl.values = true := by
  decide +kernel
theorem c1031trr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031trr.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1031trl c1031trr (by decide +kernel) c1031trl_closed c1031trr_closed
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 14592239437
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0c0020f0833f3f37ccd0f340f13ff3ffc3337fcd
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 14912239437
noncomputable def c1033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c1033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ffc03c70f10ff33fcc3f0cfcf3f0ffc
noncomputable def c1033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1033tll c1033tlr
noncomputable def c1033trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cc2f3083c2cf34fcd3337ccd0f37fcd
noncomputable def c1033trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33ff08333cccff33
noncomputable def c1033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1033trl c1033trr
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033tll_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tll.values = true := by
  decide +kernel
theorem c1033tlr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tlr.values = true := by
  decide +kernel
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1033tll c1033tlr (by decide +kernel) c1033tll_closed c1033tlr_closed
theorem c1033trl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033trl.values = true := by
  decide +kernel
theorem c1033trr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033trr.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1033trl c1033trr (by decide +kernel) c1033trl_closed c1033trr_closed
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 15104239437
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0ccffcd0f0833f0f34ccdf3340f13ff3ffc0fc4fcd
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 15168239437
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfcfcf3c3c3cf00fcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc333ff343c20cffccd0f340f13ff3ffc3334fcd
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 15232239437
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1036tll c1036tlr
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfc3c2ff340c20ccc3cd3337ccd03c43fc3ff3ffc0334fcd
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 15363439437
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccd0f083ce03f00f100c3c3030f0cf1
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 15369839437
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0cfc00e00083c203380f133c4c3c00c3c3003f0ccd
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 15373039437
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fc33f0338ccd0f083ce33c4c3103c4c3c00c3c3003f0c0d
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 15379439437
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3c43f3c003f00cfc3cfc0fff0000c0f03003cc0303c
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc03ce03f38033f0c3343fcd0f3c433f10ffc403c2
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 15385839437
noncomputable def c1041tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f03f0ffc0c3cfcc00f000c3c300cc3cf0
noncomputable def c1041tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7ffc03c4cf1f3f03fcfcf00fc33f0ffc
noncomputable def c1041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1041tll c1041tlr
noncomputable def c1041trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380020c083c2f334fcd3fc7ff13337fcd
noncomputable def c1041trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfffce0cfcf3ffc383cef03830e3c38fce
noncomputable def c1041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1041trl c1041trr
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041tll_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tll.values = true := by
  decide +kernel
theorem c1041tlr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tlr.values = true := by
  decide +kernel
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1041tll c1041tlr (by decide +kernel) c1041tll_closed c1041tlr_closed
theorem c1041trl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041trl.values = true := by
  decide +kernel
theorem c1041trr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041trr.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1041trl c1041trr (by decide +kernel) c1041trl_closed c1041trr_closed
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 15395439437
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f3cfc03c7c3c00c3c3030f00fc
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fe3337ccd0f08ffe
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 15398639437
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccd0f083fe03f00f100c3c3030f0cf1
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 15401839437
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cf1f3c4ccd30f00fc00c3030f0c00f1
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fe0f0bc3e33f8ffe
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 15405039437
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343c2f3c7c0d3337c3103c4c3c00c3c3003f0cf1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc33f3cfff3ffff8c3ff3f83fe3ffbc3f
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 15411439437
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ffbffe0cffccd0f0bff10fc4ff133343fe
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 15414639437
noncomputable def c1047tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2afa8e377c433eb78ddf10cfa80037c4abea000df10cfa8e377c4019e0001231f57800048c00000000600cf48000180abd200006000030003794
noncomputable def c1047tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6780035257d5e000d4940000003281000038de6640005e379997d5e01c6b70067c6f1adc000c38ddf300035e377cc019e01c6b71f57c6f1adc
noncomputable def c1047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953559898052) c1047tll c1047tlr
noncomputable def c1047trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6530200011bccc09f578e37555019f78dd555f57de37555019b78de2a5f56de378a97d5a000e2a40668e378a97d5a38de2a40678e37555
noncomputable def c1047trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcfac6ea6bfabeb1ba9afccfa806a6bfabea01a9afc00346ea6bf33eb1bc6edaafac6f1bb633ea01c6edaafa8071bb6000d1bc6ed8003006a6bf
noncomputable def c1047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805772214) c1047trl c1047trr
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514648745) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 6 3 5 0x2afa99f57d5e033c0030000), c1047t⟩
theorem c1047tll_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tll.values = true := by
  decide +kernel
theorem c1047tlr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tlr.values = true := by
  decide +kernel
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953559898052) c1047tll c1047tlr (by decide +kernel) c1047tll_closed c1047tlr_closed
theorem c1047trl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047trl.values = true := by
  decide +kernel
theorem c1047trr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047trr.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805772214) c1047trl c1047trr (by decide +kernel) c1047trl_closed c1047trr_closed
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514648745) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 15417839437
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf10ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcffefff833ff3343c23fc7ff133343fe
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 16768239437
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370fc03c70f1c0f0c3c00c0c30f0c00fc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff3033c0c33fcf08fc23334cc20f08303
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 16832239437
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3f00f1c3c703c30f3c3000c0c3000f00fc
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc303cc0cf030f0b3c2030b0c23308fc2
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
