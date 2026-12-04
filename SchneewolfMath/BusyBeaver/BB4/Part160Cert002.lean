import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c176M : Machine 4 := unpackMachine4 14117349097
noncomputable def c176tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x6ebc1a14a6072a4003424876a400342486ab41a14a604e6c0000600000000006006e2c0000600822c000060000340002220
noncomputable def c176tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x76a61a5868872a50a5868876a50a5868872a61a586880ef61a57e786ebd2c34a606ae40036e740ef50a57e786eec0038284
noncomputable def c176tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7332897704544) c176tlll c176tllr
noncomputable def c176tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x72dc003242d6eee1a56f0c00000030a010014000100d6ae61a56efc003c19d66c0003d2bf66c06ae50a56efc6eed0a56f0c
noncomputable def c176tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x6ae52c330a56ae41a130a56eec1a130a50001fb32c3d7704003242d000001128350000eb32c3d0e9c003546d
noncomputable def c176tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8167954261037) c176tlrl c176tlrr
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1027571137192) c176tll c176tlr
noncomputable def c176trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8940e0276de1a544bd001c19d60f5001d2bf60f576dd0a544bd0ed50a53cb50ed61a53cb572dd0a544bd72de1a544bd
noncomputable def c176trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xed419d72ce001ceb36a5a001dfb36a5a001c1aa7a9e0e9c000364600000081a160000eb01e1e0001fb01e1e001c0114e52
noncomputable def c176trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 429264386) c176trll c176trlr
noncomputable def c176trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x76dd0985eee0ed50985ae60ed61985ae672dd0985eee6ae52a252de001d29e7ad66ae419252de6eec19252de6eed2a252de
noncomputable def c176trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x76dd2c3769776dc1a1769772dd2c376977704000160f76de1985eee6eec192530672dc000160f72dc1a17697
noncomputable def c176trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7893639782126) c176trrl c176trrr
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1019295527630) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7622807990437) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x12c34afdfb33ace1a542941a10674011000c000), (unpackWindows 9 2 7 0x1dc16eedab976ddcb70ed43a7001c000), c176t⟩
theorem c176tlll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlll.values = true := by
  decide +kernel
theorem c176tllr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tllr.values = true := by
  decide +kernel
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7332897704544) c176tlll c176tllr (by decide +kernel) c176tlll_closed c176tllr_closed
theorem c176tlrl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlrl.values = true := by
  decide +kernel
theorem c176tlrr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlrr.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8167954261037) c176tlrl c176tlrr (by decide +kernel) c176tlrl_closed c176tlrr_closed
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1027571137192) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trll.values = true := by
  decide +kernel
theorem c176trlr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trlr.values = true := by
  decide +kernel
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 429264386) c176trll c176trlr (by decide +kernel) c176trll_closed c176trlr_closed
theorem c176trrl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trrl.values = true := by
  decide +kernel
theorem c176trrr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trrr.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7893639782126) c176trrl c176trrr (by decide +kernel) c176trrl_closed c176trrr_closed
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1019295527630) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7622807990437) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 15397349097
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a978000281794a0000a052f280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d330a528000281
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5e7ab6ad480074bcaf294a528000), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 16677349097
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d3300000003281
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e7800002783824bce0000e09a978000382000139e0e0807a80006ce
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2092588598146) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5e7ab6ad4a5e779ce739c0038000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2092588598146) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 20517349097
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15d4d000e01d7594002800050d003201d6ba0000000328101ee000f4d4f76801d8c43dda000d350f76800f8a400000000600f76800018000260002aa007c8003ae8
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbb620003afeed88000ef7000e0056fa80038eb5beabb520001e3c07b80006d601ee01d5b58000000a99600000ae8e0800056ba38200003aeb278003807acde
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15424869) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00540018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15424869) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160
