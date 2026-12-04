import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def c386M : Machine 4 := unpackMachine4 14367101217
noncomputable def c386tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x578003c257dde000f094000495251500018928a0400002b828100003c494540068000a980000000ca06ef4800018000000000600af48000180841200006000002a4a281
noncomputable def c386tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbef892a4f5f0be24a93d842ea92a4f4002e24a93d2bef892a4f4afbaa4a93dbbeea92a4f40000015c357c20000f0961080003c25000aa92a4f5f0baa4a93d
noncomputable def c386tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299820784677) c386tlll c386tllr
noncomputable def c386tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21082a4abc1015f892af06ef82a4abc185dea92af04af82a4abc17c20a92af0610b807893d015ea92af06efb807893d000a01e24f4afb807893d7c2e01e24f5f77aa4abc1
noncomputable def c386tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ddf2549576177c95255d7c2001e2f061080078bc1015f2549576108624abc12be001e2f06ef8624abc185df892af04af8624abc17c21892af06ef80078bc1
noncomputable def c386tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162484882369) c386tlrl c386tlrr
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270932805949) c386tll c386tlr
noncomputable def c386trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c9527aa2bef2549eaa1080f1255dbbe03c49575f080f1255d000a0000c39f778f1255d85de3c49576108495255dbbe12549575f08495255d015e3c49574af80f1255d
noncomputable def c386trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85de000123df08000048f7c2e000df8a10b80037e2000a0055f8aefb8f127aa7c2e3c49ea80028f127aa7c2f2549eaa10bc9527aa2bee3c49eaa10b8f127aa
noncomputable def c386trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228684330922) c386trll c386trlr
noncomputable def c386trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21082a4a84b015f892a12e177aa4a84b015ea92a12df77aa4a84b7c20a92a12caf80f1282bbbe03c4a0aeef8495282b00000019a5caf8495282b8421254a0ae1080f1282b
noncomputable def c386trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbe0000e18e1080003863842001e212c05780004d72be0000e18df77807884b85de01e212e108624a84b85df892a12df08624a84b015e01e212df08007884b
noncomputable def c386trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162484881483) c386trrl c386trrr
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890217103) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753843643741) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf000547894952c494a9280018000), (unpackWindows 13 3 5 0x42177c2f77dcafbc2107c2177c0af842ef7dde02bc0028000), c386t⟩
theorem c386tlll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlll.values = true := by
  decide +kernel
theorem c386tllr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tllr.values = true := by
  decide +kernel
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299820784677) c386tlll c386tllr (by decide +kernel) c386tlll_closed c386tllr_closed
theorem c386tlrl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlrl.values = true := by
  decide +kernel
theorem c386tlrr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlrr.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162484882369) c386tlrl c386tlrr (by decide +kernel) c386tlrl_closed c386tlrr_closed
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270932805949) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trll.values = true := by
  decide +kernel
theorem c386trlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trlr.values = true := by
  decide +kernel
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228684330922) c386trll c386trlr (by decide +kernel) c386trll_closed c386trlr_closed
theorem c386trrl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trrl.values = true := by
  decide +kernel
theorem c386trrr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trrr.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162484881483) c386trrl c386trrr (by decide +kernel) c386trrl_closed c386trrr_closed
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890217103) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753843643741) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 14559101217
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3ff30fc3c3fcf00f0c3fc30000c03030fc0c3f330
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d030343c0d0cc34000d000c40331003c4300d
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e0f0c830f20f3c8ffcd3c334fccd3cf343032
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3c0fcfc3f3ccfcff033c00cfc033cc0c003f
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 14623101217
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334330d0fc3400f1fffc0003100cc40c0d
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0c3c83cf20c03830323f334f3cd3ff343c32
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfc003f3f00cf3033fc0cf03f
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 14687101217
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0fc3c0fcf0ffcc3f3303fcc0f0f0ff0c03c303f0c0f030000c03030fc0c0f330
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd0033430cd03c34030d0cc343f0d003c40c3100cc7fff0fcfc0fff0000c40c0d
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc030f038f0030f3c83f320c3c8300e0f0c8ffcd0c0c8f3cd3f33433cd0ff343332
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfc3c3f3f0fcf33f0c0fcffc3000fcfcc33fc0cf0c33cf0cf03f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 14815101217
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334330d0fc3400f1fffc0003100cc40c0d
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0c3c83cf20c03830323f334f3cd3ff343c32
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfc003f3f0ccf3333fcccf03f
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 14879101217
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2c66005f4d66f88003d250000005f4d40000f545150000ac514540006b145150162000f4940006a8a2810000000ca04000628a281001a0002e6000000001802c520000601f1480001808cda0002e6000002fa281
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58ea8ac4d01638a2b1366f8e28ac4d000a01ea914002df58a458cdf7d62916337807aa45000b4562914b198f5453d7c663d514f4b19eb1453d2c66ac514f5f19ab1453d7c67ac514f6337d158a45
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137148980533) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eb148aa000aac522aa337ab148aa000a0000c38b1980037e97c66000dfa6337800030e2c660be9f84b19ea8a7e17c67aa29f84b19e28a7e101620beb1366f882fac4d7c678a29f85f1982fa7e1
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26f880004df9be201ea74c05880004df9be37d6274e6f8d1589d301637d6274c058807a9d37c660019afc00000066972c660019afc00280178ea000a3d522aa3378f548aa8cde005e3a8058d1589d3
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420192135338) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678158044237) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5f401eafac5158002e3d5358a2b14d5158a280018000), (unpackWindows 7 3 5 0xf8ccb19cdf1016319bc0028000), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137148980533) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420192135338) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678158044237) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 14943101217
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf12515015e000f094000624a28100000ae0a040004ad2515001a0002a60000000328100000000600af480001808bd200006000005a4a281
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8be201e24f62f8e25693d000a01e24f4af8807893d8be3695a4f4002e25693d000000570d4002da5693d2be3695a4f4af8e25693d
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136612027429) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22f88f127da2be2000df88af8cad27da8be32b49f68af88f127da000a0000c38002cad27aa7c5f2b4ad140578f12b457c5e3c4ad140028f127aa
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15e000135df17e2568cb015e01e232df1780788cb015f695a32df17da568cb000a0055f89f17800048f00000019a5c057e2568cb
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403168434146) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23566560069) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf1895ad2b00151e252b480018000), (unpackWindows 6 3 5 0x22f895f17c5e02bc0028000), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136612027429) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403168434146) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23566560069) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 15007101217
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c62000f0940000015c35015e000f0940005ad251500003c49455f188003c2500018928a04000000328100016928a06314800018000000000600af48000180001a0002a6000002b8281
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf88f16b457c623c5ad16318e2d6b452be38b5ad15f18e2d6b45015e3c5ad15f18dad6b458c636b5ad14057dad6b45000b8b5a4f4002807893d2be36b5ad14057e2d6b45
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766339389) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57e2d68cb015e01e232c00000066977c62000123e318800048f015f6b5a32c002dad27aa000a3c49eaa3188078b452be201e2d15f188078b45000a0000c3800280157e2
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf880038e38c62000e38df1880788db7c623c5a36e3188f168db8c6201e236df18e2d68db8c638b5a36e318dad68db2be36b5a36df18dad68db2be38b5a36caf88f168db
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488103639) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411774176069) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x781e2d8b5ad6b00151e256b480018000), (unpackWindows 6 3 5 0x2318be312be202bc0028000), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766339389) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488103639) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411774176069) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 15199101217
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc00031fc3c3fcf0fcfc3fc30fccc3f030000c030300f0c3ff30
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf334fccd0033430cd3c334330d03c340c0d00cc400f100c343f0d
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf038f0330c3c83cf20c0383c320ccc8ffcd3cf343fcd0c0c83f32
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc003f3c0fcfc3f3f3ccf3f33ccccff333c3ccfff3
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 14111901297
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f33033100c0c303333331
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff303803fc334cf2f3cb03f
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 14109189217
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0c08c0e03c403030c00cd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 14365349217
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e3038003033430200c0c3003c40c2
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 15005349217
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc03f303803330cc30203080f100c0c30033400e
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 14237509217
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400203c70f100c0c3000c400d
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0c3c30c03f30380030c0b3023c0b003
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 14301509217
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc00e3038003033400200c0c3003c4302
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 14365509217
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e030c0cd00c0c3003c4302
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 14557509217
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0c3c30c03f330bcc2cc08f02fc08c0e
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 14877509217
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b30203370cdf0080f1c3c4c3100c0c30f0c4c0d
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03ff0cc0f3c3cc033c0cf00efc0800e3038c33
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 14941509217
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc0cd00c0c3003c4302
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 15005509217
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xccda38c63e3336c6318f8ccda000e3e009ec63ebe8057b18fafa333680718f8027a38fafa009e807ebe8057a01fafa3336800018000000000600d368000180001e0002ea015e8e3ebe8
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x131f5fdd400ac7d7f7500123f5fdd6b99c631f350000005fcf400a8fd7f75ae6638c7cd6b998071f354e6638c7cd6b998003f3501a6000fcd53998003f354e6601c7cd5399c631f35
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x29e5c0000fdaa9b00017f6920c15cc63ed4e0001ebfb55ab99800068f057238fb53815c807ed4e027238fb538003007ed4e000a00014380007afed26027201fb53809cc63ed4e
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9c8fd79fb02731f5e7ec15c80039fb002a01fb3ac004fafeceb000c005e7ec00a8fdaee700131f6bb9d399c63e6df4e6601f9b7d3998e3e6df00123f6bb9c00ac7daee7
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28319942367) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3138306) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf5fd18f871f007e8fae3f5c00bc6311c6201c40018000), (unpackWindows 9 3 5 0x2b902720056b99a73301a600240030000), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28319942367) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3138306) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 14366309217
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c3003340302000c03030003c4300e
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 15006309217
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3336c6318f8ccda38c63e2b36c6318f8ccda01c63e333680038f8acda01c63e2b368e318f8027b18fafa009e807ebe8027a38fafa3336800018000000000602b368000180001e0002ea2b3680038f8
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa00014380007afed2600131f5fdd40000017f3d00123f5fdd400002fe3024d6718c7cd53598e31f354e6638c7cd53598071f354d66000fcd53998003f354e6601c7cd5399c631f35
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1359807e6df4d660001b7d39980006df00123f6bb5c00482fea9b0013ebfaa6c004c7daed700017f6920c09cc63ed4e00017f1920c09c8e3ed4e027201fb53809a8e3ed4e026b18fb538000000a797
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26b1f5e7ec09cc7d79fb026a3f5e7ec09a80179fb0272005e7ec09c8fd79fb00120bfb3ac0048fdaee700131f6bb9d359c63e6df4d6638f9b7d3998e3e6df4e6718f9b7c004fafeceb
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346875418335) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473797454) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x7afe05fd18f871f007e8fae3f5c00bc6311c6201c40018000), (unpackWindows 6 3 5 0x9c81354e669acc0048000), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346875418335) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473797454) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 14366789217
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc00c3000fc0c033c038030e00c0c03320033430cd003c400300c0c0f0300c3c4300e
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 14494789217
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf10334f3000c0c30f0c3f30
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00300fcf0e303bc0e0c3bf0e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 15006789217
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1b54d0d1451806d53514514600025f451819706d53400034601b54d003451800073c000064a0025f003819700000000000c01b54d000003000003c000064a0025f0d181970
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1980702000140000283800090e06607d00025181981f400070006538125b55145180d400000006603d25b54000380d496d50034603525b54345180d400070006603d
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x901981b5b0002606606d6c00006607090300000000a3c5c000700028f4f0096d1460715801d300000a660000206607098025b00381c560096c34607158000066058903
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x96d1819560c000981981b730096c0019560c025b0e06558300024381c7dbc000946071f6f25b5400e0359c96d50d180d6725b551460359c000901981b73
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165841572203879) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26744350) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x206600198114600d18000e04606438190006514510d14400d10000c0000), (unpackWindows 5 3 6 0x25b25b5400090001c0000), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165841572203879) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26744350) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 15134789217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334ff10334cf1ffc00f10fc7cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfc0333f3bfce00fccce3c3bf0ef038fcd0cc8c0e0c3bcce
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 15326789217
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f34ff103c4cf10337f30f3c3c3000c0c303cc3ff0
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3f300cc0f300fff0ef33830e303bc0e3c3bfce
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14366949217
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc00c3000fc0c033c038030e00c0c30f20c3340332003c400300c0c0f03000334300e
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 14494949217
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c40cd3334f3000c0c30f0c3f30
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00300fcf0e303bc0e0c3bf0e
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 15006949217
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d54d0d1451887553514514620026145189b787553400034621d54d003451880076400006ca0026100389b780000000000c01d54d000003000003c00006ca002610d189b78
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x500000a0e0000006e2587800090e26e28500025189b8a14000001b8870225d55145188d400000006e23d25d54000388d497550034623525d54345188d400070006e265
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c415tll c415tlr
noncomputable def c415trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x901b89d5b0002626e2756c00006e27890300000000a3c5c00070002994f0074c000029b800070006d38a0097400e27958025d0d189e56009751462795800006e258903
noncomputable def c415trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x975189b562c000989b89d7b00974001b562c025d0e26d58b00024389e85dc00094627a17725d5400e235bc97550d188d6f25d55146235bc000901b89d7b
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166391328017775) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2310577702) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x226e201b8914620d18800e24626c389b0006d14510d14400d10000c0000), (unpackWindows 5 3 6 0x25d25d5400090001c0000), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trl.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trr.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166391328017775) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2310577702) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 15134949217
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccd0f343f1ffc00f10337cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfc0333f3bfce00fccce3c3bf0ef038cf23fc8c0e0c3bcce
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 15326949217
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33233c8ccd03c40cd3f37f30f3c3c3000c0c303cc3ff0
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3f300cc0f300fff0ef33830e303bc0e3c3bfce
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 14239109217
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80cdc334c3203c70f100c0c30c0c700d
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fcc0eccc8f32fccbc03
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 14303109217
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c3370320ccb0f100c0c3003c40cd
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fcc03fccb00e303bc03
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 14367109217
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff30c03f3038f32fcc8cc30cc80cdc3340f100c0c30c3c7332
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14879109217
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc8c0e33cfc0d00c0c3003c40cd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 14943109217
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f330fccc3f030000c030303c0c03330
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03803320ccc83ccd0c334f0cd03334fccd
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c422tll c422tlr
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0fc0c3f0f0fc303f3f3cc003f3c0fcf0f3030cc30f33cc3bf00e00c38330efcc383cf3
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 15007109217
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd0333400f1fcfc3fff0003343f30fc3c3f030000c030300ccc3fcf0
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfcff3f000fcf03f030fc3f0e0c3cc300e3ff3403320cc383cf3
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 15263109217
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3433203c40cd3337f30f3c3c3000c0c303cc3ff0
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfccf33fcc03f0f38033303830e3c38333
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 14367909217
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3c3833230380c30334ff003c4f3000c0c3033c03cd
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 14236877217
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303830303c403030c00cd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 14301517217
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e0c0c0cd00c0c3003c40c2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 14364877217
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c0c3003c4c0e
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 14557037217
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f30fcc3c3000c303030c3330
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c7ff0f3c33f03fc0031
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3312) c429tll c429tlr
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfc303f33bfce00fcf0e303bc0e3008ccd0f34fcd3c0bf0e
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3312) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 14557517217
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca06bc5807edd8af17edfb7600078fd68b000000000602bc58000180001e0003280007efd68b0
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbbf599540000019f3d000a3f59954b5e6fdbf2d00019f18a04b5e0003f2d2d783f6fcb40007ad1f3d
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75260545) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcf8c0c05a8019e4a000168f8c0c002833ee1a000a0ccabc4002800040e000b68fb86805afad1e4a
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17800665ec05afb7eb730179eb465ecb5e00005e70001eb31e5cb5e0fd65c72d79bf5971c05a807eb73
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34711) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765668081) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf6fc0cfad1f007edfb63f6c00cefd61fadeb440018000), (unpackWindows 4 3 5 0x2d7802d40028000), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75260545) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34711) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765668081) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 14558637217
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf0e0c0c03f30c8f3233343cd3f34c0e
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 14559117217
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0d3c3403100c0c303cc00f1
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03f30fc033cc8c0e3c38303
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14876877217
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10337ff003c4cf133c3cf000c0c30f0c0ff0
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc33300fcc3ff03bcce0f34fcd303bfce
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14941517217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ffccc03fccccc0e0cccf3333080cdc3340f100c0c30c3c7cc2
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 15004877257
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001838e738000383000e01d79b407b8003e3d000000679340000eb5e6d0000000ca0407d8003af0003601d6bc00098000cb000000000600f7780001803dde000d152ef4000050d
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38eb5bf3000e0066fcc003807cddfbbe20002eac07b80757d701ee0001f9c000000c99700003af367c00056bc3838dce0000e0df1b800038300000cf0e0cf77800a8a3
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3192100225923) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x191d6a01d40018000), (unpackWindows 9 3 5 0x3e3701ef77c4f77c6e7b9ce739c0038000), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3192100225923) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 15004877277
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab500001438e738000383000039cf9b40000017e45000e01cf9b4002800050e0000000ca0407d80039f0003601ce7c00088000ba800000000600f5680001803d5a000d13007a8003e35
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e73af3000e005ebcc003807cdd7ab5e00032ac07a80736cf01ea0001b7c000000a897000039f367c0004e7c3837e4e0000e0dafc800038300000bf0e0cf56800a7a3
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3466978132867) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x171ce601cc0018000), (unpackWindows 9 3 5 0x35f901eb56bcf56bf27c9ce739c0038000), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3466978132867) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 15004877457
noncomputable def c437tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1300000cb03ddf1056b5aa83ddf1ad6b5aa83ddf100015aa8000000000018001eef000001803ddf100000aa83ddf1002b5aa8
noncomputable def c437tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfb002b5af001eff00015af00001b00075af001eefad6b54d401eef000154d401eef002b54d401eef056b54d4000fb00003af0
noncomputable def c437tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011846030548) c437tlll c437tllr
noncomputable def c437tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde90000050d01effad6b5af000000000032810001bad6b5af00001b056b5af0000fb056b5af001eff056b5af0000fbad6b5af0
noncomputable def c437tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde9002b55553dde9000005553dde90001555501eefad6b5e4501eef00015e4501eef002b5e4501eef056b5e450000000019e4d
noncomputable def c437tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060856938045) c437tlrl c437tlrr
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34080568335088) c437tll c437tlr
noncomputable def c437trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf7056b5e7d00007ad6b5e6d000f7002b5e7d00007056b5e6d3dde9ad6b55550000700075e6d0000000eb5e6d00000ad6b5e6d
noncomputable def c437trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef0000a8a70000000ebcd9f00000ad6bcd9f000000033c383000050000060e000001d6bc38300000ad6bc383000000000c997
noncomputable def c437trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063766417021) c437trll c437trlr
noncomputable def c437trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf7056b57d7000f7000757d7000f7002b57d7000f7056bcfbf01eef056aa8a701eefad6aa8a7000f7002bcfbf000f7ad6bcfbf
noncomputable def c437trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x700019bf300007056b5bf300007ad6b5bf3000f7000007e7000070007cddf00007056bcddf00007ad6bcddf0000700eb5bf3
noncomputable def c437trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063766415319) c437trrl c437trrr
noncomputable def c437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011848812711) c437trl c437trr
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088417818170709) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x19ad6b5056b500eb5002b500075000150000300000), (unpackWindows 4 4 5 0xf701eef0000700000), c437t⟩
theorem c437tlll_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tlll.values = true := by
  decide +kernel
theorem c437tllr_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tllr.values = true := by
  decide +kernel
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011846030548) c437tlll c437tllr (by decide +kernel) c437tlll_closed c437tllr_closed
theorem c437tlrl_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tlrl.values = true := by
  decide +kernel
theorem c437tlrr_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tlrr.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060856938045) c437tlrl c437tlrr (by decide +kernel) c437tlrl_closed c437tlrr_closed
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34080568335088) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437trll_closed : every (GhostNGram.checkLocal c437M c437S 3) c437trll.values = true := by
  decide +kernel
theorem c437trlr_closed : every (GhostNGram.checkLocal c437M c437S 3) c437trlr.values = true := by
  decide +kernel
theorem c437trl_closed : every (GhostNGram.checkLocal c437M c437S 3) c437trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063766417021) c437trll c437trlr (by decide +kernel) c437trll_closed c437trlr_closed
theorem c437trrl_closed : every (GhostNGram.checkLocal c437M c437S 3) c437trrl.values = true := by
  decide +kernel
theorem c437trrr_closed : every (GhostNGram.checkLocal c437M c437S 3) c437trrr.values = true := by
  decide +kernel
theorem c437trr_closed : every (GhostNGram.checkLocal c437M c437S 3) c437trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063766415319) c437trrl c437trrr (by decide +kernel) c437trrl_closed c437trrr_closed
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 3) c437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011848812711) c437trl c437trr (by decide +kernel) c437trl_closed c437trr_closed
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 3) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088417818170709) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part174
