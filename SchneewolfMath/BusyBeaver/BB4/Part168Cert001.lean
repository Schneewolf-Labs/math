import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c49M : Machine 4 := unpackMachine4 21063061217
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c400313c3c3f0f0c00c7c0f00c3c300f0000c000f0303c330f0
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30037c00dfcfc4000dc003433f1ccfc4c3f100fc703f1f0fc4f3f1
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3430020cf3733cd3cf3703cd30f37c0cdc0334c0cd00f37c3cd
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03fcc00c003fc00fff0ce3000f30ce0c03830ce3c3383003
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 21063069217
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6224f556514c000100caa28000302000a00014398ae0008c4a0000000ca0400049f561500000000600002a24faa801540000a040c50112e3d
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3140d4a1cc0066a50b2b0001285a0cd8ae001a96301540449e5caa2800891b0001042100c0005a0840300010b4100d5cc0000d23
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34636803) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x3528581a9011285a1a941127da08821084200040000), (unpackWindows 7 3 5 0xc570006018a015455140028000), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34636803) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 21063093217
noncomputable def c51tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c51tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c43ff0cffc0c031cf3c033f00c3c330f00f3c333f0
noncomputable def c51tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c51tlll c51tllr
noncomputable def c51tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c34c3f133fc4c00d033c4ccf133cc400f1303c403f1
noncomputable def c51tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0080fcd33f3730023333403cd00334c0cd03334c3cd
noncomputable def c51tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c51tlrl c51tlrr
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c51tll c51tlr
noncomputable def c51trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b300e0f03b3c0eccf0b3fc2cfc0b30c2cf308300e
noncomputable def c51trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00f3fce3000c30030f33b3ccecfc3830cecc33b33ce
noncomputable def c51trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c51trll c51trlr
noncomputable def c51trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc330f0c3f03cfc0cc0c30cc0f33030f00f3c0330c0ccf03
noncomputable def c51trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff333fcc3ff330fcc33f000fcc03f030fccf3f
noncomputable def c51trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c51trrl c51trrr
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c51t⟩
theorem c51tlll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlll.values = true := by
  decide +kernel
theorem c51tllr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tllr.values = true := by
  decide +kernel
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c51tlll c51tllr (by decide +kernel) c51tlll_closed c51tllr_closed
theorem c51tlrl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlrl.values = true := by
  decide +kernel
theorem c51tlrr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlrr.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c51tlrl c51tlrr (by decide +kernel) c51tlrl_closed c51tlrr_closed
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trll.values = true := by
  decide +kernel
theorem c51trlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trlr.values = true := by
  decide +kernel
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c51trll c51trlr (by decide +kernel) c51trll_closed c51trlr_closed
theorem c51trrl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trrl.values = true := by
  decide +kernel
theorem c51trrr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trrr.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c51trrl c51trrr (by decide +kernel) c51trrl_closed c51trrr_closed
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 21063101217
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116d5c540005a397150000dab8a04000472e2810000d6d5c54002da2dac801540000a04002b5adac800000000600002a2d1ca8000b16b6b200000003281
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x595a2d6d701648b45b9caa28008b1b0164d6b5b5c05945ad6d7000b68e64e94530000403000a0001438002b5b593a000b16d64e80550116897
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d1c81168b6ad6d5168da2d8b5ad6b40040000), (unpackWindows 4 3 5 0x15455140028000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 21063109217
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc4cc31cffc0c03133cc433f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0b33c2cf0080f020fc08cfcd0c008c3cd3303403cd03f373002
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c0c3c030300ccc03cf00cc0030c00c30ce0c0383c0e0000f3003
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff030fccc3f303fccfc3000fcc3c3cfc0c03c303f0cc03f
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 21063117217
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc400f1cffc0c031330c433f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c2cff0b3002cf00b3f0230f340fcd30034cc0d00f34cfcd
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0303c0c0c033300c3c033000c30030f03830ce0000f3003
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc0c3f330fcc0ff33f0c003f0fc0f3f0330f0cc03f
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 21063149217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c403f1300f730f0000c000f00c3c0c031
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0c00f3003000ff30cecc008300e0c338c003
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 21063173217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c03d003c73ff0300c403f103fc033f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f0c00c3fce3000f30030c33b30020c0380ffd00ff4c3fd33ff433ce
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 21063181217
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f1fc3c403f1cc3c400f10c3c4f0f1300c4f0f0fc3c030f0000c000f0cc3c3c031
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff7c3fdf03f7c03d303f403fdfffc73ff13ffc40ff13cfc7f3f10ffc4c03d
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bf00ecc008fffdffff4300e0fff4cffdf3ff7f3fdccff4f3fd03ff73ffd
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03fcc00cc0030c00c003f3ff3bf3ce0ff3833ce3c33bf0ce3cf3bffce
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 21063189217
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c40ff00ffc33ff0cc3c033f0000c000f00c3c333f0
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300230ff40ffd33ff4c0fd00fc40ff1300f403fd
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff38300e0c33833ce03f083fc2cc30833c2ccf0b3fc2
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03f0c00f3003000fcc0ff
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 21063197217
noncomputable def c59tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c000f00c3c00cf0
noncomputable def c59tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc4c331cffc0c031330c4cf31
noncomputable def c59tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c59tlll c59tllr
noncomputable def c59tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330233ff73002cf008c3fd30cf4cf3d00ff40ffd
noncomputable def c59tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3383c0e0c33b3fc2cc30b3cc2ccf08300e
noncomputable def c59tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c59tlrl c59tlrr
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c59tll c59tlr
noncomputable def c59trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33030f00f3c0330c0c0c033000c3003cc00ccc03
noncomputable def c59trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330c30c3cc30f3f0303c0ccf030fc0cc0c3
noncomputable def c59trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c59trll c59trlr
noncomputable def c59trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fcff0c003f300fccfc3cf30cc3c303f0c3fc3
noncomputable def c59trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf3f00cfcc33f03cfcc0ff
noncomputable def c59trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52287) c59trrl c59trrr
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c59t⟩
theorem c59tlll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlll.values = true := by
  decide +kernel
theorem c59tllr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tllr.values = true := by
  decide +kernel
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c59tlll c59tllr (by decide +kernel) c59tlll_closed c59tllr_closed
theorem c59tlrl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlrl.values = true := by
  decide +kernel
theorem c59tlrr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlrr.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c59tlrl c59tlrr (by decide +kernel) c59tlrl_closed c59tlrr_closed
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trll.values = true := by
  decide +kernel
theorem c59trlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trlr.values = true := by
  decide +kernel
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c59trll c59trlr (by decide +kernel) c59trll_closed c59trlr_closed
theorem c59trrl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trrl.values = true := by
  decide +kernel
theorem c59trrr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trrr.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52287) c59trrl c59trrr (by decide +kernel) c59trrl_closed c59trrr_closed
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 22343045217
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33002cc3c4f0f1fc3c400f1000c0c031f00c430f1
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc003f300fc30033c03bf00e3000f3003
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 23623045217
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0033308c0e300cc0203080f100c3031c3c70c2
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 711053537
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c3c003c00c0c3003c3031
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333038ccef33b0cdffc700d0334c02
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21191077217
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcce00cf0333008c0ec0340cdc334cce
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 711093217
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c43330000c3303000cc33330
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033cc038330eccc3b3002303340ccd33334300e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1991101217
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc203370cd300bcc2
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 3271101217
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703100c0c3000c4331
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc203370cd300bcc2
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 4551101217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30c0c7331
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038033c0cccc2c334002300bcc2
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 5831101217
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30c0c7331
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033c0cfcc2c334c023308c0e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 9671101217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f3130c7c3100c0c30c0c4331
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff308c0ec0cfc0203370cd3008cc2
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 10951101217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30c0c7331
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc2c334c02f00bcc2
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 12231101217
noncomputable def c71tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2df3cfffec377cf3fffb02df20fffec0b7cff9ffb0ddf3fe7fec377c83fffb02df2007fec0b7cf3fcfb02df3fff3ec0b7c8000fb000000000600a6480001802df20ff3ec377c801ffb0
noncomputable def c71tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cabfffe3c372affff8f02cabcffe3c0b2a83ff8f0dcaa0ffe3c372af3ff8f02cabfe7e3c0b2a801f8f0dcaa007e3c0b2af3fc8b8ddf3ffffec0b2a83fc8b82cabfff22e372aff9f8f0
noncomputable def c71tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789468676016) c71tlll c71tllr
noncomputable def c71tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x165fe4795405903f1e55000bf8f2f24002f1ceda9000bc8f2f2405dfe3cbc92a8a01f2e640007f8e7150155fe39c5400071ce2810000000ca0400039ce2810001c739c554530003e25
noncomputable def c71tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x516e007f99405bff9fe650177fff1d74002fffc75d2a8bfff1d7405b801fe65000bcff1d7400283fc75d2a8a0ff1d740597ff1e550165cfc7954bb973f1e552ee5ffc7954aa2f3fc75d
noncomputable def c71tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805578939989) c71tlrl c71tlrr
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c71tll c71tlr
noncomputable def c71trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc73a4e8002ff8e93a2a8a0000c08bbbffffe65000bfe39db4002800050e016fffff99545bf3ffe652eefcfff994bbb83ffe65016e0fff99545b83ffe65016fcfff99545bffffe65
noncomputable def c71trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ee40ff2aec05973fcabb0165fe3aaed45300004832de4000183c05903fcabb016fffc65c805bf3f19722eefcfc65c805b83f1972516e000e5c805bff919722eee0fc65c8bbbfff1972
noncomputable def c71trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25232468282) c71trll c71trlr
noncomputable def c71trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdde5cffd91cb797fff647dde40ffd91f7797f9f6472de40ffd91cb7973ff647dde4007d91cb797ffc6472de4007d91cb7903fc6470165fff2aecbb97ffcabb2de5cff191cb797f9f647
noncomputable def c71trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x145bffecccb2eefffb332cbbbf3ecccb016fcfb332d45bf3ecccb016fffb332c05b83ecccb516e0fb332c05bff8cccb016e003332d45b800cccb516ffe3332cbbb83ecccb
noncomputable def c71trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3812186125895) c71trrl c71trrr
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805696424635) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1399085203045) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xffffcffc1ffff9f003ffff39fe03fcffe3cfc41f8ff91ff1dc7380018000), (unpackWindows 11 3 5 0x2ecbbba8b7016e5dc805900aa514c55140028000), c71t⟩
theorem c71tlll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlll.values = true := by
  decide +kernel
theorem c71tllr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tllr.values = true := by
  decide +kernel
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789468676016) c71tlll c71tllr (by decide +kernel) c71tlll_closed c71tllr_closed
theorem c71tlrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrl.values = true := by
  decide +kernel
theorem c71tlrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrr.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805578939989) c71tlrl c71tlrr (by decide +kernel) c71tlrl_closed c71tlrr_closed
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trll.values = true := by
  decide +kernel
theorem c71trlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trlr.values = true := by
  decide +kernel
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25232468282) c71trll c71trlr (by decide +kernel) c71trll_closed c71trlr_closed
theorem c71trrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrl.values = true := by
  decide +kernel
theorem c71trrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrr.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3812186125895) c71trrl c71trrr (by decide +kernel) c71trrl_closed c71trrr_closed
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805696424635) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1399085203045) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 14791101217
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16071101217
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc4c3100c0c30c0c4331
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff308c0ec0cfc0203370cd3008cc2
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 17351101217
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 22471101217
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c0c30c0c4f31
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f303bc0ec0cccc203370cd300bcc2
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 23751101217
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 711109237
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1303303100c303030c00f1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc0ec0cc0f33c0bf023008302cc08c0e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 711109257
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 711109277
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc33703100c0c3030300f1
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 711109297
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 711109337
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd33c40f1c3c7cf1303000cc030c3000c3030f0c3031
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3fc3b30e3c3b033f03bf02303b30230083023c0830e
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 711109357
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cdc0c40f100c0c3030330f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c0e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 711109377
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c303033031
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303cc00e0c0b3023c0b00e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 711109437
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd30f303100c0c30f0c00f1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cc3b03303ccc0e0c0b3023c0830e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 711109457
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703100c0c3030f3c31
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303ccf02f008302cc0bf02
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 711109477
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c40cdc33703100c0c3030f00f1
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c0e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 711109497
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd333703103c7c3000c0c3030f30f1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc3b033f0cc30ecc3bf02cc08f023038f0e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 711109537
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc0ff0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334ff1ffc700dc3c43f13ff303103c73f1
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0c3b3023c0bf02300bc02cf34fcdff34302
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f338fce3c3bf0e333bfce
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 711109557
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c3c03c4c02
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 711109577
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00800d03370cdc0c40f100c0c3030f30f1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f330380ce0c0b3023c0b0ce
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1991117217
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3373f1c0370f1c0c40f10fc4ff0f3c03f003c003030c3c3033c3ff0
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f3ccc30f0ccf03330cf3333338c02303b3cd33343cd3f34fce
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 3271117217
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0fc40f1c3c700dffc3cf03fc3c3000c0c3033c3031
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fccccc330cccf333f38c0e3338fcd0f373cd300b033
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 4551117217
noncomputable def c93tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ff000c7cf000c0c3033c0ff0
noncomputable def c93tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xb3cd3f370cdc3c400d03343cd
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c93tll c93tlr
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f30f033c00fccccf330c3f0330f3803330380c20f0800e0338333
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tll.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tlr.values = true := by
  decide +kernel
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 8391117217
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x167558554530003b250012eac636005500002810000000ca0545980038d8001318c6360002c6ceaa800000000600a648000180001367562c0004d6318d8
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550e367172a8a01da66c0003aac483000118d920c00056364832a8a0000c08002800050e000158c6c940003ab1b252a8a01c6d354530000483
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73603877) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe36b3aaeac6b18c63100e31b380018000), (unpackWindows 5 3 5 0xaa514c55140028000), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73603877) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 10951117217
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3733cd03f34c0cd300c400f10cf373ff03cfc03ff00cfc00030cc0c0f0f0ccfc0fff0
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0fcfccc0f0f33ccf333303ccc3f33300cf3c020c0380c02cff3730020f0083333
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 16071117217
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff0c0c4cf000c0c30f0c3cf0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3337ff133c7cf13fc700d
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f03bcceff38c02cf34fcdff34c0e
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33f0cc333cccff33
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 17351117217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf34ccd0f340cdc3c700dc3370313fc3ff033c003030c3c30f3c00f1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fccccf330cfcc333f3b0333038c023308fc23338333
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 21191117217
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f00f3c33cf03f3c0ff303c3c0f030000c330303ccc00cf0
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3373ccd3033430cdcc334c00d30c3400f13ffc0c03100fc4cf0d
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc30330c03830ce0f3383fcdcff3733cd30f3433cd03f373002
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cff3f3300cfcc33fccccc0f330f0cf3c330cccc3f33
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 22471117217
noncomputable def c99tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c033f0fc3c03cf03f3c0ff300c3c0f030000c330303ccc0f0f0
noncomputable def c99tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c40cf1333c7ccf1003c4c0f10ffc0fff0300c7c0f1
noncomputable def c99tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c99tlll c99tllr
noncomputable def c99tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd0c334c30d33c34c0cd33fc7cff1ff3c4c3f1f0fc4c00d
noncomputable def c99tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf37fccd00f34c3cd0f3373ccd03334cccdf3334fccd
noncomputable def c99tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c99tlrl c99tlrr
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c99tll c99tlr
noncomputable def c99trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330e3cc38300ecc038330e0ff373fcdfcf340fcd33f373002
noncomputable def c99trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0cf33cecff38c033ffc3b30ce0fc3b3f0e3fc3b3cce
noncomputable def c99trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c99trll c99trlr
noncomputable def c99trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0f330fccf3f33cccccf333cf0cc03330cccff333
noncomputable def c99trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcffcf3f0fcff3f3ffccfc0f3f0ccff333f3ccfccf3f
noncomputable def c99trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246591) c99trrl c99trrr
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c99t⟩
theorem c99tlll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlll.values = true := by
  decide +kernel
theorem c99tllr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tllr.values = true := by
  decide +kernel
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c99tlll c99tllr (by decide +kernel) c99tlll_closed c99tllr_closed
theorem c99tlrl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlrl.values = true := by
  decide +kernel
theorem c99tlrr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlrr.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c99tlrl c99tlrr (by decide +kernel) c99tlrl_closed c99tlrr_closed
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trll.values = true := by
  decide +kernel
theorem c99trlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trlr.values = true := by
  decide +kernel
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c99trll c99trlr (by decide +kernel) c99trll_closed c99trlr_closed
theorem c99trrl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trrl.values = true := by
  decide +kernel
theorem c99trrr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trrr.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246591) c99trrl c99trrr (by decide +kernel) c99trrl_closed c99trrr_closed
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 711133537
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38ccefff4c02303bcce
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 711173217
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc33ff0300c733f0000c330300cfc00ff0
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0330c03833ce0ff38cffd303f4c3fd03ff73002
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 711181217
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f038ccef338c02c0f40fdc3f4c0e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 3271189217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d03f70fdc0c40f100c0c3000c70f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033cfc2c3083c2cf08c0e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 4551189217
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3000c40f1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c00e0f0b3c23f08c0e
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 5831189217
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f40f100c0c30c0c70f1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c033cf08fc2303b033
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 8391189217
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd333f4ccf1303c40cf1303f73330300c40330000c330300ccc000f1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf300cc00cf3033f300e0cc3b33c200f0833c20c03b330e
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 9671189217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40f13cc7f31c3c7c310cc703100c0c3030c7331
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf303b033c03f3c23f0bcc2f008cc20f0bfc2
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 16071189217
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230f40fdc3f40f1c3c703100c0c3030c403d
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc33b03300fffc2303b3c2c3083c23f080ce
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 17351189217
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f083c2cf08c0ec3f70f103f703100c0c3003c4c02
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 18631189217
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083c2c3f4cfdf3f40f1c3c7c3000c0c30c0c40fd
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330ff3ce3f38c0e3f0bfc20f3bfce
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 21191189217
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc3031f3c03f000c0c3033c33f0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70fd0ff73fdffc703d0fc73f13fc40fd
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bfc23038cce0f0b3c23008cc2f308fc2
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff033cf38fceff3b03f
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 22471189217
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdffc73f13fc703df3c70f133c703100c0c3003c43f1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccccef33b03f3038fc2ff083c2330bcc2cf0bc0e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 711197237
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c30c033ccc
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033c3f4c0230383f3
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 711197257
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33008c0ec0cfcf3
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 711197277
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c7ccc00c0c303330031
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033300b00e30383f3
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 711197377
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7ccc00c0c303333031
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccf0e303830ecc3b033
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 711197477
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c7cfc00c0c3033f3031
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0333008c0ef0383f3
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 711197537
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc031cfff0fffc33ff0f3fc03ff03ffc0cff33ff03c3f00ff0000c330300ffc333fc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcc3fce300cf33f30c038cffdcc008c3fd03fc4c0fd03ff433ce
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 711197577
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7cfc00c0c3033f3031
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccfce30383cecf3b033
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
