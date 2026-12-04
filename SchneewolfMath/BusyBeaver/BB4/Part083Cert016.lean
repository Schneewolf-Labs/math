import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1855M : Machine 4 := unpackMachine4 21270279207
noncomputable def c1855tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf300f0c00f30030c00fc033f00cc3030f00ccc000f0030c00000000c0303000cc00cf00
noncomputable def c1855tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c31330c43c31030c70031cc0c70c31cff00cfc00ff000fc00cf0333c0c3f000031
noncomputable def c1855tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c1855tlll c1855tllr
noncomputable def c1855tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3034300dcc0343ff10cfc733f1cffc43cf10c3c730f10fcc40f31c3cc4cf31cfcc73cf1
noncomputable def c1855tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cdcfc3430cd33c340f0dc3c343f0d0cc37030d30c373c0d330343c0d00c37330d
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199693) c1855tlrl c1855tlrr
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1855tll c1855tlr
noncomputable def c1855trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cb0cf2333cb30f2303c830f2033c800f20ff373fcd0cf343ccdcf334fccdccf3700f2
noncomputable def c1855trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333300cccc33c3f38c3ce03f38cfce00f3b0cce33338c0ce0033b00ce0333b03ce
noncomputable def c1855trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1855trll c1855trlr
noncomputable def c1855trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc33f3ccfcf03f3333cc03f330fcc0cf3c03ccc0f333cccc33303ccf0f33003cf0cf3
noncomputable def c1855trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfffc0ffcc3ff333ffcf3f303fc03fff0cffcc3f30cffc03f33fccc03f330fccf3f
noncomputable def c1855trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c1855trrl c1855trrr
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c1855t⟩
theorem c1855tlll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlll.values = true := by
  decide +kernel
theorem c1855tllr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tllr.values = true := by
  decide +kernel
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c1855tlll c1855tllr (by decide +kernel) c1855tlll_closed c1855tllr_closed
theorem c1855tlrl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlrl.values = true := by
  decide +kernel
theorem c1855tlrr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlrr.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199693) c1855tlrl c1855tlrr (by decide +kernel) c1855tlrl_closed c1855tlrr_closed
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trll.values = true := by
  decide +kernel
theorem c1855trlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trlr.values = true := by
  decide +kernel
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1855trll c1855trlr (by decide +kernel) c1855trll_closed c1855trlr_closed
theorem c1855trrl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trrl.values = true := by
  decide +kernel
theorem c1855trrr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trrr.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c1855trrl c1855trrr (by decide +kernel) c1855trrl_closed c1855trrr_closed
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 21273479207
noncomputable def c1856tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0c3f00fcc00cf0333c03c3003cc00000030c0cc3033cc0
noncomputable def c1856tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc7033130cc43331c00c730310ff033fc0000c40331
noncomputable def c1856tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c1856tlll c1856tllr
noncomputable def c1856tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc34030dc0c34c30dcfcc4300dc3cc4cf310fcc7300d
noncomputable def c1856tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33730cd3c3343ccd0fc373f0d03c370f0d33c3430cd
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1856tlrl c1856tlrr
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1856tll c1856tlr
noncomputable def c1856trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c8c0f2033cb0cf2cff3400f20cf3733cd0ff3700f2
noncomputable def c1856trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc00f3c03ccc0f3c3338cccecf3c8c0ce03338c033
noncomputable def c1856trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1856trll c1856trlr
noncomputable def c1856trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc0ff3c3fcccff330fcc33f3333cc03f3c0fcf33f3
noncomputable def c1856trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ffc0ffcc3fff3cfcc0ff30cffc33f33cfcccff
noncomputable def c1856trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1856trrl c1856trrr
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1856t⟩
theorem c1856tlll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlll.values = true := by
  decide +kernel
theorem c1856tllr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tllr.values = true := by
  decide +kernel
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c1856tlll c1856tllr (by decide +kernel) c1856tlll_closed c1856tllr_closed
theorem c1856tlrl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlrl.values = true := by
  decide +kernel
theorem c1856tlrr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlrr.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1856tlrl c1856tlrr (by decide +kernel) c1856tlrl_closed c1856tlrr_closed
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trll.values = true := by
  decide +kernel
theorem c1856trlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trlr.values = true := by
  decide +kernel
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1856trll c1856trlr (by decide +kernel) c1856trll_closed c1856trlr_closed
theorem c1856trrl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trrl.values = true := by
  decide +kernel
theorem c1856trrr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trrr.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1856trrl c1856trrr (by decide +kernel) c1856trrl_closed c1856trrr_closed
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 21276679207
noncomputable def c1857tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xabd527eb42af569fad03375bfea41add6ffa90abd679cae00029b5e4833753fea4002423dc40000000080002403dc4000978f7101add4ffa90
noncomputable def c1857tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xba3b5e305402401501dba10023056e8c008c15ba1b5e3054002d78501ba10003055a2c0005016890001404c2c0005010000021406e8c000c15
noncomputable def c1857tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 52143588609) c1857tlll c1857tllr
noncomputable def c1857tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x6b75a992d6133feaadd33752992d5add4a64b53375a992d52c6d79a3dabd154ba752c4001a3d0097854074000f712254b100268f6af455ae9d
noncomputable def c1857tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xabd156bbf40002147026aa9faabd6aaa7eaaf5abd154bbf5aab9caaf5aaae72abd6af56674e5c5affaab76af54674e532ae72abd4caa7eaaf5
noncomputable def c1857tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 151196183261) c1857tlrl c1857tlrr
noncomputable def c1857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 606162973) c1857tll c1857tlr
noncomputable def c1857trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x4b1154a5a92c455a96aba315464cae84559932ba315664ca33001562ec5a00558bb16801542684c005509a33001542684c00558bae84551932
noncomputable def c1857trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xf6e085854fdb9e161532500023c5c942d78f17f6e005854e330000b0bc5a0002c2c00051c9038cc000240f16800090384c0002c2c940000f17
noncomputable def c1857trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 142539229443) c1857trll c1857trlr
noncomputable def c1857trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xf6e519e61fdb966798784ca6dddee3329b777bc5aa6dddec04803f17301208fc5cfdd0552767f6e0858d6fdb9e1635bf741569d9c049e3f173
noncomputable def c1857trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x32a5bff7adaa96ffdebaaa5a7f7acca94ffdeb6aa53ff7ac0496a6dc7aaa679f72f79055bfa7f6e599e63f790553fa7012529b71eaa949fdeb
noncomputable def c1857trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 265101408655) c1857trrl c1857trrr
noncomputable def c1857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 265080103771) c1857trl c1857trr
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31540994) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 2 6 0x5bf53f679a6d5a95295a7527b5e59951915615478f08f00f785085005002000), (unpackWindows 16 2 6 0xabd6b73374b1f6eaaa6aa32aba3ba1c5a0128cc84c009000), c1857t⟩
theorem c1857tlll_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tlll.values = true := by
  decide +kernel
theorem c1857tllr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tllr.values = true := by
  decide +kernel
theorem c1857tll_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 52143588609) c1857tlll c1857tllr (by decide +kernel) c1857tlll_closed c1857tllr_closed
theorem c1857tlrl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tlrl.values = true := by
  decide +kernel
theorem c1857tlrr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tlrr.values = true := by
  decide +kernel
theorem c1857tlr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 151196183261) c1857tlrl c1857tlrr (by decide +kernel) c1857tlrl_closed c1857tlrr_closed
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 606162973) c1857tll c1857tlr (by decide +kernel) c1857tll_closed c1857tlr_closed
theorem c1857trll_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trll.values = true := by
  decide +kernel
theorem c1857trlr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trlr.values = true := by
  decide +kernel
theorem c1857trl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 142539229443) c1857trll c1857trlr (by decide +kernel) c1857trll_closed c1857trlr_closed
theorem c1857trrl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trrl.values = true := by
  decide +kernel
theorem c1857trrr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trrr.values = true := by
  decide +kernel
theorem c1857trr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 265101408655) c1857trrl c1857trrr (by decide +kernel) c1857trrl_closed c1857trrr_closed
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 265080103771) c1857trl c1857trr (by decide +kernel) c1857trl_closed c1857trr_closed
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31540994) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 21279879207
noncomputable def c1858tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfc003f030fc00cf033cc03f30333c0333000cc0c330330c00000030c03c3003cc0
noncomputable def c1858tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f10fcc73f31c3cc7333103cc4cf3130cc40331c0cc70031cff000031cc0c43331
noncomputable def c1858tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c1858tlll c1858tllr
noncomputable def c1858tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30d00c37030d0c0373ff13ffc7300d3cfc433f1ccfc73cf13c3c43cf13f3c43ff1
noncomputable def c1858tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cdcf334f0cd0f334fccd0c3343f0dcfc370f0dccc340f0d33c3730cd
noncomputable def c1858tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1858tlrl c1858tlrr
noncomputable def c1858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1858tll c1858tlr
noncomputable def c1858trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303ce3333803ce0333b3cf23033b0cce333c80cf2c33cb00f2cff3400f2303c83cf2
noncomputable def c1858trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f33ccccc0f3330ccc0333c0ccc3333cff38cfce0ff380fce0cf3b33cec3f38c033
noncomputable def c1858trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1858trll c1858trlr
noncomputable def c1858trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3ccfcc0ff330fcc03f3c0fcc33f3c33ccc0f3033cc00f30fccf3f33c03ccccf3
noncomputable def c1858trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff00ffcc0ff333ff03ff33cfc0f3fc3cfcc33f300ffc03ff0cffcf3f
noncomputable def c1858trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c1858trrl c1858trrr
noncomputable def c1858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c1858trl c1858trr
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1858t⟩
theorem c1858tlll_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tlll.values = true := by
  decide +kernel
theorem c1858tllr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tllr.values = true := by
  decide +kernel
theorem c1858tll_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c1858tlll c1858tllr (by decide +kernel) c1858tlll_closed c1858tllr_closed
theorem c1858tlrl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tlrl.values = true := by
  decide +kernel
theorem c1858tlrr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tlrr.values = true := by
  decide +kernel
theorem c1858tlr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1858tlrl c1858tlrr (by decide +kernel) c1858tlrl_closed c1858tlrr_closed
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1858tll c1858tlr (by decide +kernel) c1858tll_closed c1858tlr_closed
theorem c1858trll_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trll.values = true := by
  decide +kernel
theorem c1858trlr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trlr.values = true := by
  decide +kernel
theorem c1858trl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1858trll c1858trlr (by decide +kernel) c1858trll_closed c1858trlr_closed
theorem c1858trrl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trrl.values = true := by
  decide +kernel
theorem c1858trrr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trrr.values = true := by
  decide +kernel
theorem c1858trr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c1858trrl c1858trrr (by decide +kernel) c1858trrl_closed c1858trrr_closed
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c1858trl c1858trr (by decide +kernel) c1858trl_closed c1858trr_closed
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 21289479207
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc337330d0c334c30d00c37030d0cc34300dc00c730313c30000000c30330c0000c7300d
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03fccfccc03f30fcc03f3c0fcc33f3c03ccc033003ccc0f2003cb00f2303f8c0f3
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 21302279207
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f003cc03f3303f830cd003c8c03300c3730310c03433c00000030c0000c40f0d
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 21305479207
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0cf34030d03fc4300d03c340031cc0c433c00000030c00ff0033f1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03fccc03f303fcc033003ccc0fe003c80ff203ff803f3
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 21308679207
noncomputable def c1862tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f030fc00cf0333c03cf003cc0cf30330c00000030c03c300fcc0
noncomputable def c1862tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f31cfcc40f31c3cc4cf31000c700310ff033fc03ff033031
noncomputable def c1862tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c1862tlll c1862tllr
noncomputable def c1862tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc3430cdc3c34cf0d0fc34330dccc37030dcc034030d30c340f0d
noncomputable def c1862tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcd003c8f3cd0ff373fcd3f33433cd3c3343ccdcf33733cd
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1862tlrl c1862tlrr
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1862tll c1862tlr
noncomputable def c1862trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc8c0fec0fc8c3f20cfc83cf2cf3cb0cf2303c80cf2333c803f2
noncomputable def c1862trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c0fcc0cf3c33ccccf3003cf00f3c33f8ccfe300ccc0f3
noncomputable def c1862trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1862trll c1862trlr
noncomputable def c1862trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3ff3cff3ff3300ffc03fc3fcccff30cfcf33f303fcc3ff3
noncomputable def c1862trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3fffc3ff03fff0fff00fff03fff03fcccfff33fcc3ff
noncomputable def c1862trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c1862trrl c1862trrr
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c1862t⟩
theorem c1862tlll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlll.values = true := by
  decide +kernel
theorem c1862tllr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tllr.values = true := by
  decide +kernel
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c1862tlll c1862tllr (by decide +kernel) c1862tlll_closed c1862tllr_closed
theorem c1862tlrl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlrl.values = true := by
  decide +kernel
theorem c1862tlrr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlrr.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1862tlrl c1862tlrr (by decide +kernel) c1862tlrl_closed c1862tlrr_closed
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trll.values = true := by
  decide +kernel
theorem c1862trlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trlr.values = true := by
  decide +kernel
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1862trll c1862trlr (by decide +kernel) c1862trll_closed c1862trlr_closed
theorem c1862trrl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trrl.values = true := by
  decide +kernel
theorem c1862trrr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trrr.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c1862trrl c1862trrr (by decide +kernel) c1862trrl_closed c1862trrr_closed
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 21311879207
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc337330d0c334c30d00c37030d0cc34300dc00c730313c30000000c30330c0000c7300d
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03fccfccc03f30fcc03f3c0fcc33f3c03ccc033003ccc0f2003cb00f2303f8c0f3
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 22550279207
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3ce0fcf33f3f34ff13334031000030033c40f2
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 22582279207
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc0f20ffb03f3334cf13fc403100003c00cc4fcd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 23811079207
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03f3fc83f3c3fc0f233c8ccd00000313f343f2
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 25110279207
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x138716474000570eb2500000008a04000570e2810012011647409880b876802635ae1da000056b87580000000040000496b875800135ae1d623a58000281
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5975ad6b85365d6b5ae105965ad6b8536596b5ae18e965ad6b8416580b5ae14d9602d6b84004d70eb4502635c3b4d4004970eb454d960016b863a580b5ae1
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40936418613) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x229d20c00038a7483002d5ad70b809b56b5c2e4c755ad70b800b16b5c2e026c5ad70b931d0005c2e00000114e0800061c5382026c02d70b931d16b5c2e
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4804d8cb0013873632c00b56b85bb026d5ae16ed31d56b85bb002c5ae16ec09b16b85bb02640009a5c099570e697026c02e16ed31d16b85bb
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313454687627) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2449698675425) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad705ae005c56b52d6a02d6b8761c5008a00140010000), (unpackWindows 6 3 5 0x131d0136002c04c40048000), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40936418613) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313454687627) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2449698675425) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 25142279207
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0370031cc0c4f00d3cf03f3c00000033c0ccf000031
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337ff0d0c33730cd0fc373f0dc3c34cf0df3c34ff0d
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cfc0330c3cf30f3f03c8c0fe003cb00f2303cbc0fe
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fcf3f3fcfccc03ff0fcc33f300fcf03f330fcf33f3
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 774295287
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303c80ce00ccc31303430c000000c00c4ccd
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 806295287
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c400310c0c7300c00000000c0c030030c
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc033003ccc0fe0c33400f2003f80033
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 774295487
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03100cf000313c0c4303c00000c03cf00f3303c
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc0ccf0330c3cf30ce0c33400f20c338f0ce
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 777495487
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3433c00c7c3100f0c3c0000c00f003c3c
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc33f0cccf303c8cce3037c0d3337cce
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 790295487
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f3c00c433c0000c3cf0f0f3c
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cfcce33340f2333bc33
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 793495487
noncomputable def c1874tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000003c30f033c
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0dfcc7cf1ffc430d
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1874tll c1874tlr
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccf33ccff33f3ccc333f3bfce3338fcdff340f2f33bc33
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tll.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tlr.values = true := by
  decide +kernel
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 796695487
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7f3c00c7c31f0f033c000003c30f0f3c
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbccd3f37fcd3c37f0dffc4c0df034ccd
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fce0c38f0e0038c0ef03bf0e
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3f0ccf33fccccf3
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 806295487
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f3f3f80f233fbc33f034031f0c7c3c0000c3c0cf0ccd
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 825495487
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdf037f0df3c7c31fcc7ff1fcf033c3cf0c3c0000300f0f0031
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cfc33fccfcf33ff8cfef3fbfcd0f34fcd03cbffe
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 828695487
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccdf0c7c0df334f3cfcf3c3c0000c3c0cf0031
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccffefffbcfe0fc8cfe0ffbc33
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 2063911207
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3003c0330c380ce03ccccd03c8c310000031303400e
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 14863911207
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f30fcc0ce003830e00cc0323034ccd30c4000300003100340f2
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 2095911207
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef034ccd03c8c31000300000c7c31
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc3f3303fcfe0cf80fe33fbc33
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 14895911207
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef034ccd03cbc310003c0000c4c0d
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf30fcfcfef0f833e33f8c33
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 14863919207
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fc0ce33340f200cc00d30c4f3133000003000f0000c430d
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 14895919207
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf310037cc000c4c313c03f000000c00f000cc0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc3f300fcc3f03c80fe0c34f0d3334033
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 777535227
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce00fccc03d0c3f400f23c030003100003c000cc000f031
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 780735227
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf30ce303ccc00ec00c800f20c33b303d3c0c4303d3c0300000f0000f000000c430fd
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 790335227
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c00c7c0c0c30f0ccc000c000030000c030c0
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce333bccefcc4cfdf0c43313cc40f2
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 793535227
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7c0cfc30031c300cc00003000cc03cc0
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0fcc0f20338cce3cf7f3d3cc7f310cf4cfd
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 796735227
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7f3130f7c3100c4c313cc7c0cc303cc0cc00000c003c00fc03f0c
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcce03cc0ce3c3bf0e333bc0e0038c0e0ccbf3d33f403203c830e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 806335227
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0fe33f40f233f803130c4c0c0003000f033c31
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 809535227
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfe03cbc3d33f40fef0c403130c7c000003000f030c3d
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 822335227
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803f33c0c430fd003c800cc00f30000c00003c0003c0300031
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 828735227
noncomputable def c1893tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x3d82959972688001a48a62000692189802a2549a200048a093d55d8440000000800f30000a0824f002305093eb5d844
noncomputable def c1893tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xa6069d99f268127667ca6049d99f2681a7667cb6901289d209806a2749a200069a2988001a6882601289d2da406a274
noncomputable def c1893tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 66068342364) c1893tlll c1893tllr
noncomputable def c1893tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x95d13c76da6b7e0ac0000021404024214f1db6975f82b189ab7e0aca607eb99f1899d7e0ac82675f82b209ab7e0ac
noncomputable def c1893tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9ad69da6566b5276995a6d49da654fb5a7699582601a7626da4069d896260127626098049d8962601a7624fb5276995
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39661507889) c1893tlrl c1893tlrr
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 165389461116) c1893tll c1893tlr
noncomputable def c1893trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x3d849d9668002b5d1260092955cf8025fad73e0000851c080017447023ed7eba6566b5fae995a6d7eba65400155d126
noncomputable def c1893trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xa6d69d7e9a981fae59a3ed69d7e9a6b5a75fa6a6069d9668f61fae59aa6049d9668f61a7659a9a069d966a681fae59a
noncomputable def c1893trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 165375600026) c1893trll c1893trlr
noncomputable def c1893trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xb69adfaed893eb7ebb6626adfaeda09ab7ebb662675faeda099d7ebb69ad7eb7e9a9b5fadfa624f75faedada5d7ebb6
noncomputable def c1893trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2da6b96d83b69765b60d89ab96d83826ae5b60d899d96d83000447240c93dd96d6324fae5b58e099d96d83
noncomputable def c1893trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 5359875) c1893trrl c1893trrr
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67477626790) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 179141306773) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 6 0x7ebadf75f69d49d01aad75572950125d100a085002000), (unpackWindows 12 2 6 0xa6d9ad3edb69826626a609a03d824f009000), c1893t⟩
theorem c1893tlll_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tlll.values = true := by
  decide +kernel
theorem c1893tllr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tllr.values = true := by
  decide +kernel
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 66068342364) c1893tlll c1893tllr (by decide +kernel) c1893tlll_closed c1893tllr_closed
theorem c1893tlrl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tlrl.values = true := by
  decide +kernel
theorem c1893tlrr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tlrr.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39661507889) c1893tlrl c1893tlrr (by decide +kernel) c1893tlrl_closed c1893tlrr_closed
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 165389461116) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trll_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trll.values = true := by
  decide +kernel
theorem c1893trlr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trlr.values = true := by
  decide +kernel
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 165375600026) c1893trll c1893trlr (by decide +kernel) c1893trll_closed c1893trlr_closed
theorem c1893trrl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trrl.values = true := by
  decide +kernel
theorem c1893trrr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trrr.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 5359875) c1893trrl c1893trrr (by decide +kernel) c1893trrl_closed c1893trrr_closed
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67477626790) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 179141306773) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 8451135247
noncomputable def c1894tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf030fc0ccc03333c0cff00f00c3fc003f00cfc033c0000003300003c03ff00
noncomputable def c1894tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcccccf333ccc3c333f0cc3f330ff0cffc303f0c33c33cf0ccfc3330cc
noncomputable def c1894tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c1894tlll c1894tllr
noncomputable def c1894tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3100fc7cc31030c4cc3133cc40031300c4ffccfcf333fccfff33c031
noncomputable def c1894tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3dcf0f4cc3df00f40c3df30f4cff1f3fc40ff130fc7c3f1c3fc4c03d
noncomputable def c1894tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1894tlrl c1894tlrr
noncomputable def c1894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1894tll c1894tlr
noncomputable def c1894trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff4c3fdf33f43cfdf0ff7c0fd0c3f7cf3dff0f4cf3d303f4ccfd
noncomputable def c1894trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf23f3cbf0f2cc3c8f0f20f3cbfffd003c83ffd33ff7cffd3fff430f2
noncomputable def c1894trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1894trll c1894trlr
noncomputable def c1894trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff300fcc0ff3cffcf3ff23ffcbcff203fc8cff20ffcbfff2
noncomputable def c1894trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3cf3cffcf3c33cf30f3fc3cfccf3c0fcf
noncomputable def c1894trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c1894trrl c1894trrr
noncomputable def c1894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1894trl c1894trr
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1894t⟩
theorem c1894tlll_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tlll.values = true := by
  decide +kernel
theorem c1894tllr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tllr.values = true := by
  decide +kernel
theorem c1894tll_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c1894tlll c1894tllr (by decide +kernel) c1894tlll_closed c1894tllr_closed
theorem c1894tlrl_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tlrl.values = true := by
  decide +kernel
theorem c1894tlrr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tlrr.values = true := by
  decide +kernel
theorem c1894tlr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1894tlrl c1894tlrr (by decide +kernel) c1894tlrl_closed c1894tlrr_closed
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1894tll c1894tlr (by decide +kernel) c1894tll_closed c1894tlr_closed
theorem c1894trll_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894trll.values = true := by
  decide +kernel
theorem c1894trlr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894trlr.values = true := by
  decide +kernel
theorem c1894trl_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1894trll c1894trlr (by decide +kernel) c1894trll_closed c1894trlr_closed
theorem c1894trrl_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894trrl.values = true := by
  decide +kernel
theorem c1894trrr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894trrr.values = true := by
  decide +kernel
theorem c1894trr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c1894trrl c1894trrr (by decide +kernel) c1894trrl_closed c1894trrr_closed
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1894trl c1894trr (by decide +kernel) c1894trl_closed c1894trr_closed
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 9731135247
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cf3c30fd003c8f0f2000c7c0310000033c03c0300f3d
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 21251135247
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc33ff003c830fd00ff4f0f2f00c40fcc000c4f00c0000330000c330c03d
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 771135267
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f3c0c80f233ccc3df0f7c0c0003c0000c4cfd
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 774335287
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f7f0fd0c0c730310c3f7f00c000c7000c00000000c3c0330031
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f300fcf03f3f0fcfc0ce000cc00cec03cbc0f2c033bc033
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 777535287
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f73031000f7003dfc03000310000030003c0330031
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcf03f3f0fccf3f3f033bc033003cb00f2f03c803f3
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 780735287
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd000c830fd0c0f7303dcc3f40031c00c4f00c00000f000fc0333031
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f300fcf03f3f0fcfc033003cf000ec03cbc0f2f033b00f3
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 790335287
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03300fcc30fd003cbc0ce000c7303100000f3003c0303c3d
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 793535287
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc4303d000c4f00c3cc333031cf300f0c00f30030c000000f000cc300fcc0
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33cc03f3f00cc3ccecf33bc0f3003c830fd0f3f4333d00cf7c33dcccf7c0ce
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3f00), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 806335287
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc03f3303fbc0fe300cf30310c3f4f00c00003300c000c400f2
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 809535287
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc03f30c3f400f2f03fb30310c0f4f00c00000f000000c7303d
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
