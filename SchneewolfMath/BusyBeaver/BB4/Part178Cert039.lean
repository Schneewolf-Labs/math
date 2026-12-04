import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3429M : Machine 4 := unpackMachine4 3693021217
noncomputable def c3429tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17b84e767b001600025f617b832767b05ee099d9ec005832767b0016139d9ec005831967b05ee0c659ec005801367b00000000060305300001805ee004d9ec005826767b0
noncomputable def c3429tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e0a000ea640028009b2d00013b31856abc4ecc615000004d9856abc26cc6150000cb3185400026cc2810000000ca04000598c28100009b31856abc32cc615
noncomputable def c3429tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936683889281) c3429tlll c3429tllr
noncomputable def c3429tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc16a99cecb57baa673b2dc16ac64ecb57bab193b2d016a99cecb705a8133b2d5eea04cecb705ad98cb2dc16a0026cb405ad98cb2d016a04cecb405ab193b2d
noncomputable def c3429tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb3b3eb06abdcecfac1aaf69b3eb04002b2cfac1aaf6cb3eb057bace73b2d000a04beb0405ace73b2dc16ac9cecb57bab273b2dc16b39cecb4002a6cfac1
noncomputable def c3429tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24346311469) c3429tlrl c3429tlrr
noncomputable def c3429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293448493) c3429tll c3429tlr
noncomputable def c3429trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2abdce766552d576633784002ce766555e0ac9d9956abdb2766555e0b39d9955782a676655aaf699d9955782b1966555e0a04d9954002b196655000a99d9954002b276655
noncomputable def c3429trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a00256f805a81365be000b3b320caabdcecc832000a04da0caabda6cc832000acb320cb05a800058e5e0a0000c08002800058e000a9b320caabdb2cc832
noncomputable def c3429trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778948101741) c3429trll c3429trlr
noncomputable def c3429trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d56000309cb5580099db5eeb39d96f805580004832d56000120c05ab2765be5eeac9d96f805aa6765be016ac6596f97bab1965be5eea99d96f805ace765be
noncomputable def c3429trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d5739ce76f755ce739dbdd5699ce76cb55b2739dbdd56c9ce76cb55b1939dbdd56c64e76cb5581339db2d57663276f755d98c9dbdd5604ce76cb55a6739db
noncomputable def c3429trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802522491355) c3429trrl c3429trrr
noncomputable def c3429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1630612448702) c3429trl c3429trr
noncomputable def c3429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672360021) c3429tl c3429tr
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cecc9d933b3196026d39cd939a673632604ce76632cc4d9966300048000), (unpackWindows 9 3 5 0x557baaf0bdd705a80b52d56bc140028000), c3429t⟩
theorem c3429tlll_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tlll.values = true := by
  decide +kernel
theorem c3429tllr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tllr.values = true := by
  decide +kernel
theorem c3429tll_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936683889281) c3429tlll c3429tllr (by decide +kernel) c3429tlll_closed c3429tllr_closed
theorem c3429tlrl_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tlrl.values = true := by
  decide +kernel
theorem c3429tlrr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tlrr.values = true := by
  decide +kernel
theorem c3429tlr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24346311469) c3429tlrl c3429tlrr (by decide +kernel) c3429tlrl_closed c3429tlrr_closed
theorem c3429tl_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293448493) c3429tll c3429tlr (by decide +kernel) c3429tll_closed c3429tlr_closed
theorem c3429trll_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trll.values = true := by
  decide +kernel
theorem c3429trlr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trlr.values = true := by
  decide +kernel
theorem c3429trl_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778948101741) c3429trll c3429trlr (by decide +kernel) c3429trll_closed c3429trlr_closed
theorem c3429trrl_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trrl.values = true := by
  decide +kernel
theorem c3429trrr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trrr.values = true := by
  decide +kernel
theorem c3429trr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802522491355) c3429trrl c3429trrr (by decide +kernel) c3429trrl_closed c3429trrr_closed
theorem c3429tr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1630612448702) c3429trl c3429trr (by decide +kernel) c3429trl_closed c3429trr_closed
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672360021) c3429tl c3429tr (by decide +kernel) c3429tl_closed c3429tr_closed
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 4973021217
noncomputable def c3430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f1fcfc433f1003c7c0f1ccfc40c313f0c4c0f0000c30030f03c3fc31
noncomputable def c3430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff00fcc0f8f0fefc3f83302fcc0b30cdf0c3430cdf0008303e
noncomputable def c3430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c3430tl c3430tr
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c3430t⟩
theorem c3430tl_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tl.values = true := by
  decide +kernel
theorem c3430tr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tr.values = true := by
  decide +kernel
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c3430tl c3430tr (by decide +kernel) c3430tl_closed c3430tr_closed
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 6253021217
noncomputable def c3431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc4cf103c70f1f3c4c3100c7031c3c0030c0c3330cfc3c31
noncomputable def c3431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf02300bc023f34ccdf337fcd3c3430dcc34c0d003700df037f0d
noncomputable def c3431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3431tll c3431tlr
noncomputable def c3431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cc333c0cfc33cccfffef3f8ffefcf8c3ef0f8f3e33f8033
noncomputable def c3431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3f3cfc33ff0f033fccf0c3f00ff03fff30fcf3f3003f30f
noncomputable def c3431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3431trl c3431trr
noncomputable def c3431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c3431tl c3431tr
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3431t⟩
theorem c3431tll_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tll.values = true := by
  decide +kernel
theorem c3431tlr_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tlr.values = true := by
  decide +kernel
theorem c3431tl_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3431tll c3431tlr (by decide +kernel) c3431tll_closed c3431tlr_closed
theorem c3431trl_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431trl.values = true := by
  decide +kernel
theorem c3431trr_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431trr.values = true := by
  decide +kernel
theorem c3431tr_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3431trl c3431trr (by decide +kernel) c3431trl_closed c3431trr_closed
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c3431tl c3431tr (by decide +kernel) c3431tl_closed c3431tr_closed
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 10093021217
noncomputable def c3432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c70f000c3030ccc33f0
noncomputable def c3432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0dffc400d303430d
noncomputable def c3432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3432tll c3432tlr
noncomputable def c3432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f8f3efcf8f023f37fcd3008c3e
noncomputable def c3432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c3432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3432trl c3432trr
noncomputable def c3432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3432tl c3432tr
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3432t⟩
theorem c3432tll_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tll.values = true := by
  decide +kernel
theorem c3432tlr_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tlr.values = true := by
  decide +kernel
theorem c3432tl_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3432tll c3432tlr (by decide +kernel) c3432tll_closed c3432tlr_closed
theorem c3432trl_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432trl.values = true := by
  decide +kernel
theorem c3432trr_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432trr.values = true := by
  decide +kernel
theorem c3432tr_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3432trl c3432trr (by decide +kernel) c3432trl_closed c3432trr_closed
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3432tl c3432tr (by decide +kernel) c3432tl_closed c3432tr_closed
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 11373021217
noncomputable def c3433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c70f000c3030ccc33f0
noncomputable def c3433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0dffc400d303430d
noncomputable def c3433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3433tll c3433tlr
noncomputable def c3433trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f8f3efcf8f023f37fcd3008c3e
noncomputable def c3433trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c3433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3433trl c3433trr
noncomputable def c3433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3433tl c3433tr
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3433t⟩
theorem c3433tll_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tll.values = true := by
  decide +kernel
theorem c3433tlr_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tlr.values = true := by
  decide +kernel
theorem c3433tl_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3433tll c3433tlr (by decide +kernel) c3433tll_closed c3433tlr_closed
theorem c3433trl_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433trl.values = true := by
  decide +kernel
theorem c3433trr_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433trr.values = true := by
  decide +kernel
theorem c3433tr_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3433trl c3433trr (by decide +kernel) c3433trl_closed c3433trr_closed
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3433tl c3433tr (by decide +kernel) c3433tl_closed c3433tr_closed
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 12653021217
noncomputable def c3434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c7cf1c3c33f000c3030ccc0031
noncomputable def c3434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc34ccdf33430d0034c0df034f0d
noncomputable def c3434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3434tll c3434tlr
noncomputable def c3434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfefff8033f0f8f3e3008f0230fbf3e
noncomputable def c3434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ff3cfff3003fc0f
noncomputable def c3434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3434trl c3434trr
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3434t⟩
theorem c3434tll_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tll.values = true := by
  decide +kernel
theorem c3434tlr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tlr.values = true := by
  decide +kernel
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3434tll c3434tlr (by decide +kernel) c3434tll_closed c3434tlr_closed
theorem c3434trl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434trl.values = true := by
  decide +kernel
theorem c3434trr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434trr.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3434trl c3434trr (by decide +kernel) c3434trl_closed c3434trr_closed
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 15213021217
noncomputable def c3435tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e8a281015c001db40000000328100014528a0405762346a80000000060269b8000180015d18d1aa00570f146a8
noncomputable def c3435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c68d9b901663c468940598078a25000a03b66e4059c631a2500018a2945400000f4515000a001e894059e231a25
noncomputable def c3435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73966869) c3435tll c3435tlr
noncomputable def c3435trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5980074b6000b1a29ca8002e28a72a000a03d1ca8b348003c5d000b18d1534002e23454d000a3c51534002800048e
noncomputable def c3435trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cd201e234cb34e2318d32cd23c4634cb348000b9f016788d12d80598f144b601520000e0cb34c6318d3
noncomputable def c3435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098587830) c3435trl c3435trr
noncomputable def c3435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774429113) c3435tl c3435tr
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x781e2988d231a00f41e2388c6318e28a8d14001c0018000), (unpackWindows 4 3 5 0x16659a40028000), c3435t⟩
theorem c3435tll_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435tll.values = true := by
  decide +kernel
theorem c3435tlr_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435tlr.values = true := by
  decide +kernel
theorem c3435tl_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73966869) c3435tll c3435tlr (by decide +kernel) c3435tll_closed c3435tlr_closed
theorem c3435trl_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435trl.values = true := by
  decide +kernel
theorem c3435trr_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435trr.values = true := by
  decide +kernel
theorem c3435tr_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098587830) c3435trl c3435trr (by decide +kernel) c3435trl_closed c3435trr_closed
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774429113) c3435tl c3435tr (by decide +kernel) c3435tl_closed c3435tr_closed
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 16493021217
noncomputable def c3436tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abc80002810161a9d9ec005833567b001600025f6005826767b0000000006032530000180016004d9ec00584e767b0
noncomputable def c3436tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaf3ab31856abccecc6150001ab31856abca6cc61500016630a0400026cc28100009b318540004ecc615
noncomputable def c3436tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3436tlll c3436tllr
noncomputable def c3436tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc96a99cecb725a8133b2d016a99cecb725a8009b2d5e4a000ea640028009b2d016a0026cb405a8133b2d
noncomputable def c3436tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa04beb0405ab19ab2dc96ac66acb405ab353b2dc96b39cecb405aea73b2dc96ba9cecb725ab353b2d
noncomputable def c3436tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671597) c3436tlrl c3436tlrr
noncomputable def c3436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1271317) c3436tll c3436tlr
noncomputable def c3436trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea766555e4a99d9954002ce766555e4b39d99557928136655000b3b3eb04002eacfac1000a04d9954002a676655
noncomputable def c3436trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3b320cb25a800058e000a9b320c97928000302000acd59955792b3566552d576633594002800058e
noncomputable def c3436trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1619985393237) c3436trll c3436trlr
noncomputable def c3436trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156000120c05aea765be016acd596f805aa6765be000a04da0c805a80095be016a04d96f805ace765be
noncomputable def c3436trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d56c66a76cb55ea739db2d56cd4e76cb55a6739db2d56000329cb5580099db2d5604ce76cb55ce739db
noncomputable def c3436trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778865476739) c3436trrl c3436trrr
noncomputable def c3436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783075378) c3436trl c3436trr
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711785153) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x319a66ada9da73b2676026ccd4f539ce734ce604cf5664ecc4d9966300048000), (unpackWindows 7 3 5 0x155e725a80b52d56bc940028000), c3436t⟩
theorem c3436tlll_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tlll.values = true := by
  decide +kernel
theorem c3436tllr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tllr.values = true := by
  decide +kernel
theorem c3436tll_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3436tlll c3436tllr (by decide +kernel) c3436tlll_closed c3436tllr_closed
theorem c3436tlrl_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tlrl.values = true := by
  decide +kernel
theorem c3436tlrr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tlrr.values = true := by
  decide +kernel
theorem c3436tlr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671597) c3436tlrl c3436tlrr (by decide +kernel) c3436tlrl_closed c3436tlrr_closed
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1271317) c3436tll c3436tlr (by decide +kernel) c3436tll_closed c3436tlr_closed
theorem c3436trll_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436trll.values = true := by
  decide +kernel
theorem c3436trlr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436trlr.values = true := by
  decide +kernel
theorem c3436trl_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1619985393237) c3436trll c3436trlr (by decide +kernel) c3436trll_closed c3436trlr_closed
theorem c3436trrl_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436trrl.values = true := by
  decide +kernel
theorem c3436trrr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436trrr.values = true := by
  decide +kernel
theorem c3436trr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778865476739) c3436trrl c3436trrr (by decide +kernel) c3436trrl_closed c3436trrr_closed
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783075378) c3436trl c3436trr (by decide +kernel) c3436trl_closed c3436trr_closed
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711785153) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 17773021217
noncomputable def c3437tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ab31854000013661500009b30a04000000328100016630a040004ecc6150160cd59ec00584e767b00161a9d9ec005801367b0000000006017930000180016099d9ec005800097d8
noncomputable def c3437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2eacfac1aaf204d9954002a6cfac1016b666acb4002812fac1000b3b3eb0405ace73b2d016ba9cecb405a8133b2d000a0026cb579a8009b2d016a99cecb405ab353b2d
noncomputable def c3437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936818121369) c3437tll c3437tlr
noncomputable def c3437trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a80095be016a04d96f8002eacc832000a9b320c8002cecc832000a04da0caabc8000302000a0001638002b356655000b39d9954002ea766552d569b3359579a800058e
noncomputable def c3437trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb55b3539db2d57666a76cb55ce739db2d5604ce76cb55a6739db2d57a9ce76f35580004832d56000329c05ab3565be016b39d96f805aea765be0156000120cb5580099db
noncomputable def c3437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24333739454) c3437trl c3437trr
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711419477) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb334cd5b53b4e764cec04d99a9ea739ce699cc099eacc9d989b300048000), (unpackWindows 6 3 5 0x2abcaf35016a5aac0028000), c3437t⟩
theorem c3437tll_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437tll.values = true := by
  decide +kernel
theorem c3437tlr_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437tlr.values = true := by
  decide +kernel
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936818121369) c3437tll c3437tlr (by decide +kernel) c3437tll_closed c3437tlr_closed
theorem c3437trl_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437trl.values = true := by
  decide +kernel
theorem c3437trr_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437trr.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24333739454) c3437trl c3437trr (by decide +kernel) c3437trl_closed c3437trr_closed
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711419477) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 19053021217
noncomputable def c3438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c70f000c3030ccc33f0
noncomputable def c3438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0dffc400d303430d
noncomputable def c3438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3438tll c3438tlr
noncomputable def c3438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f8f3efcf8f023f37fcd3008c3e
noncomputable def c3438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3438trl c3438trr
noncomputable def c3438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3438tl c3438tr
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3438t⟩
theorem c3438tll_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tll.values = true := by
  decide +kernel
theorem c3438tlr_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tlr.values = true := by
  decide +kernel
theorem c3438tl_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3438tll c3438tlr (by decide +kernel) c3438tll_closed c3438tlr_closed
theorem c3438trl_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438trl.values = true := by
  decide +kernel
theorem c3438trr_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438trr.values = true := by
  decide +kernel
theorem c3438tr_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3438trl c3438trr (by decide +kernel) c3438trl_closed c3438trr_closed
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3438tl c3438tr (by decide +kernel) c3438tl_closed c3438tr_closed
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 22893021217
noncomputable def c3439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c70f000c3030ccc33f0
noncomputable def c3439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0dffc400d303430d
noncomputable def c3439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3439tll c3439tlr
noncomputable def c3439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f8f3efcf8f023f37fcd3008c3e
noncomputable def c3439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3439trl c3439trr
noncomputable def c3439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3439tl c3439tr
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3439t⟩
theorem c3439tll_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tll.values = true := by
  decide +kernel
theorem c3439tlr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tlr.values = true := by
  decide +kernel
theorem c3439tl_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3439tll c3439tlr (by decide +kernel) c3439tll_closed c3439tlr_closed
theorem c3439trl_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439trl.values = true := by
  decide +kernel
theorem c3439trr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439trr.values = true := by
  decide +kernel
theorem c3439tr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3439trl c3439trr (by decide +kernel) c3439trl_closed c3439trr_closed
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3439tl c3439tr (by decide +kernel) c3439tl_closed c3439tr_closed
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 24173021217
noncomputable def c3440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c70f000c3030ccc33f0
noncomputable def c3440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3337c0dffc400d303430d
noncomputable def c3440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3440tll c3440tlr
noncomputable def c3440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3eff34c023c0bc3e
noncomputable def c3440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3fffbc33fccfff3
noncomputable def c3440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3440trl c3440trr
noncomputable def c3440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3440tl c3440tr
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3440t⟩
theorem c3440tll_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tll.values = true := by
  decide +kernel
theorem c3440tlr_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tlr.values = true := by
  decide +kernel
theorem c3440tl_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3440tll c3440tlr (by decide +kernel) c3440tll_closed c3440tlr_closed
theorem c3440trl_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440trl.values = true := by
  decide +kernel
theorem c3440trr_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440trr.values = true := by
  decide +kernel
theorem c3440tr_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3440trl c3440trr (by decide +kernel) c3440trl_closed c3440trr_closed
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3440tl c3440tr (by decide +kernel) c3440tl_closed c3440tr_closed
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 25453021217
noncomputable def c3441tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf1c3c33f000c3030ccc0031
noncomputable def c3441tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcd0c34f0d0034c0df037f0d
noncomputable def c3441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3441tll c3441tlr
noncomputable def c3441trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffe3cfbf3e3c08c3ef0f8cfe
noncomputable def c3441trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c3441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3441trl c3441trr
noncomputable def c3441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3441tl c3441tr
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3441t⟩
theorem c3441tll_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tll.values = true := by
  decide +kernel
theorem c3441tlr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tlr.values = true := by
  decide +kernel
theorem c3441tl_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3441tll c3441tlr (by decide +kernel) c3441tll_closed c3441tlr_closed
theorem c3441trl_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441trl.values = true := by
  decide +kernel
theorem c3441trr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441trr.values = true := by
  decide +kernel
theorem c3441tr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3441trl c3441trr (by decide +kernel) c3441trl_closed c3441trr_closed
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3441tl c3441tr (by decide +kernel) c3441tl_closed c3441tr_closed
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 1133181217
noncomputable def c3442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3400f1303c7c0f1cf0c4fc31000c00c310f0c7fc31
noncomputable def c3442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033fcc08303ecc0f83302f0c3430cdcc334f302
noncomputable def c3442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c3442tl c3442tr
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3442t⟩
theorem c3442tl_closed : every (GhostNGram.checkLocal c3442M c3442S 2) c3442tl.values = true := by
  decide +kernel
theorem c3442tr_closed : every (GhostNGram.checkLocal c3442M c3442S 2) c3442tr.values = true := by
  decide +kernel
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 2) c3442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c3442tl c3442tr (by decide +kernel) c3442tl_closed c3442tr_closed
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 1133341217
noncomputable def c3443tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331c0cc73c313f0c7fc31330c7cc31000c00c31c30c43c31
noncomputable def c3443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30df0c3700f100c37030d3ccc7f331f0cc43331cccc400f1
noncomputable def c3443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c3443tll c3443tlr
noncomputable def c3443trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c2f030b33023cc0bf3020c33730cdc0334c0cdf03343302
noncomputable def c3443trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc303e0c0cf3033c00f8c03ecc308f0c2fc30bc03e
noncomputable def c3443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c3443trl c3443trr
noncomputable def c3443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c3443tl c3443tr
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3443t⟩
theorem c3443tll_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tll.values = true := by
  decide +kernel
theorem c3443tlr_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tlr.values = true := by
  decide +kernel
theorem c3443tl_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c3443tll c3443tlr (by decide +kernel) c3443tll_closed c3443tlr_closed
theorem c3443trl_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443trl.values = true := by
  decide +kernel
theorem c3443trr_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443trr.values = true := by
  decide +kernel
theorem c3443tr_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c3443trl c3443trr (by decide +kernel) c3443trl_closed c3443trr_closed
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c3443tl c3443tr (by decide +kernel) c3443tl_closed c3443tr_closed
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 2413501217
noncomputable def c3444tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaa93e2c4002be4f8b1000a03be2c400280079258d72001e4940029e4f8b10000f9294540001e4a2810000a92945400000032810000000060235b000018000012528a0400000f2515
noncomputable def c3444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800048e8d720001238b1a8003cd90162a7be554058bdef9552c6a03c959405880ef9550163253e554002bdf2545000a77c9514002a9f25450162792a5540589def955
noncomputable def c3444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747971909) c3444tll c3444tlr
noncomputable def c3444trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1a8000b1f015803c9eac05480003830162a7caaf8058bdf2abeae520000e0c05880f2abe0163254aaf800280f262a000aa9298a8002be4a62a0162001eaf80589df2abe
noncomputable def c3444trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1aa9ef7cb2c6af7bdf2cb1ac94f7cb2c6af929f2cb1a80ef7cb2c6a77bdf2cb1a80077cb2c6a7929f2c0563df27ab015877c9eac05629f27ab0158001df2cb1aaa4a7cb
noncomputable def c3444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23162333099) c3444trl c3444trr
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702850602) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xf7c94f91df292a403c9ef7a9ef3bdf253c077be4a549479280038000), (unpackWindows 5 3 5 0x46b92c6a02c40028000), c3444t⟩
theorem c3444tll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tll.values = true := by
  decide +kernel
theorem c3444tlr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlr.values = true := by
  decide +kernel
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747971909) c3444tll c3444tlr (by decide +kernel) c3444tll_closed c3444tlr_closed
theorem c3444trl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trl.values = true := by
  decide +kernel
theorem c3444trr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trr.values = true := by
  decide +kernel
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23162333099) c3444trl c3444trr (by decide +kernel) c3444trl_closed c3444trr_closed
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702850602) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 15213501217
noncomputable def c3445tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280079250000f929454000624a515000003c9454000494a2810000000060235b80001800000000ca040001e4a281
noncomputable def c3445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5880789550162f7be554058e1ef95501623c3e554002e1f2545000af93e2c4002e24f8b1000af7c95140028f12545
noncomputable def c3445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672069809) c3445tll c3445tlr
noncomputable def c3445trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5480003830162f7caaf8058e1f2abe01623c4aaf800280f262a000a0001238002be4a62a000b89298a80588007abe
noncomputable def c3445trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c6a01e1f2cb1ae1ef7cb2c6a3c3df2c05600077cb0158f7c9eac05661f27ab01583c49eacb1abdef7cb
noncomputable def c3445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763027786655) c3445trl c3445trr
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763027799133) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x781e2587c9ef900f21e1f87bdef7e24a7c94001c0018000), (unpackWindows 4 3 5 0x2c6a02c40028000), c3445t⟩
theorem c3445tll_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tll.values = true := by
  decide +kernel
theorem c3445tlr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tlr.values = true := by
  decide +kernel
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672069809) c3445tll c3445tlr (by decide +kernel) c3445tll_closed c3445tlr_closed
theorem c3445trl_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445trl.values = true := by
  decide +kernel
theorem c3445trr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445trr.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763027786655) c3445trl c3445trr (by decide +kernel) c3445trl_closed c3445trr_closed
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763027799133) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 1133821237
noncomputable def c3446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3c08c3ef0ccfcd0c34ccd00c40300cc000c03c4c02
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3446t⟩
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  decide +kernel
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 1133821257
noncomputable def c3447t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f0330c33433020c3080331003c4030c000c00c0c030c4030d
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c3447t⟩
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447t.values = true := by
  decide +kernel
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 1133821277
noncomputable def c3448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8ccd3f340f100c000c00c430d
noncomputable def c3448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e0c08f0230fbc33
noncomputable def c3448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3448tl c3448tr
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3448t⟩
theorem c3448tl_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tl.values = true := by
  decide +kernel
theorem c3448tr_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tr.values = true := by
  decide +kernel
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3448tl c3448tr (by decide +kernel) c3448tl_closed c3448tr_closed
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 1133821297
noncomputable def c3449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ccd3f340f100c000c00c430d
noncomputable def c3449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc3330f8f3e00cc333
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3449t⟩
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tl.values = true := by
  decide +kernel
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tr.values = true := by
  decide +kernel
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 1133821337
noncomputable def c3450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc333f3430d333403100c000c03c4c02
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3450t⟩
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450t.values = true := by
  decide +kernel
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 1133821377
noncomputable def c3451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3c08c3ef0cc0023334fcd03c403000300310c34c02
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3451t⟩
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  decide +kernel
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 1133821397
noncomputable def c3452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc03330f8f3ef0ccc023334fcd03c403000300310c34f02
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3452t⟩
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  decide +kernel
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 1133821457
noncomputable def c3453tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd6a9506cc035a03c1b31ad680f06cc001aa541b300001e906940000000060000029506940000e541a5000680f06cc
noncomputable def c3453tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32816b5b4741b300d69e906cc6b5a7a41b30006d1d06cc001ae541b300d6b9506cc6b5ae541b300d6d1d06cc
noncomputable def c3453tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844329121484) c3453tlll c3453tllr
noncomputable def c3453tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x394a535001aa5294d40d6a94a5356b5aa5294d40028007a250000e528a040001e8e281000003d1c54000294a535
noncomputable def c3453tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x35a7a394d5ad6d1ca535001a7a394d4006d1ca535035ae5294d5ad6b94a535000147294d40d6d1ca535
noncomputable def c3453tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1804903733) c3453tlrl c3453tlrr
noncomputable def c3453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43295361) c3453tll c3453tlr
noncomputable def c3453trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6d1ca9c1001ae52a7040d6b94a9c16b5ae52a7040d6a94a9c1035a001e705ad680079c1001aa52a705ad6a94a9c1
noncomputable def c3453trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b66001e9740d680f474d6b5a03d1d3400680f49c16b5b472a7040d69e8e9c16b5a7a3a705ad680f49c1
noncomputable def c3453trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57665169857) c3453trll c3453trlr
noncomputable def c3453trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd9d1ca82a0366e52a0a9ad9b94a82a000b472a0a9ad9a94a82a6b660002e78002a94a82a0366a52a0a8002b94a82a
noncomputable def c3453trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6cee0000e0dad9800785201520000e0dad980f483a03667a3a0a9ad99e8e82a000a03d20e80d98007852
noncomputable def c3453trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845176870954) c3453trrl c3453trrr
noncomputable def c3453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3453trl c3453trr
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844317840693) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d0f4751ca7294a5280038000), (unpackWindows 6 3 5 0x1ad9b5ad035a00340028000), c3453t⟩
theorem c3453tlll_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tlll.values = true := by
  decide +kernel
theorem c3453tllr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tllr.values = true := by
  decide +kernel
theorem c3453tll_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844329121484) c3453tlll c3453tllr (by decide +kernel) c3453tlll_closed c3453tllr_closed
theorem c3453tlrl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tlrl.values = true := by
  decide +kernel
theorem c3453tlrr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tlrr.values = true := by
  decide +kernel
theorem c3453tlr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1804903733) c3453tlrl c3453tlrr (by decide +kernel) c3453tlrl_closed c3453tlrr_closed
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43295361) c3453tll c3453tlr (by decide +kernel) c3453tll_closed c3453tlr_closed
theorem c3453trll_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trll.values = true := by
  decide +kernel
theorem c3453trlr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trlr.values = true := by
  decide +kernel
theorem c3453trl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57665169857) c3453trll c3453trlr (by decide +kernel) c3453trll_closed c3453trlr_closed
theorem c3453trrl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trrl.values = true := by
  decide +kernel
theorem c3453trrr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trrr.values = true := by
  decide +kernel
theorem c3453trr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845176870954) c3453trrl c3453trrr (by decide +kernel) c3453trrl_closed c3453trrr_closed
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3453trl c3453trr (by decide +kernel) c3453trl_closed c3453trr_closed
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844317840693) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 1133821557
noncomputable def c3454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc333f3430d333403100c003c03c4c02
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  decide +kernel
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 1133821577
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3430d333403100c033000f00f1
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e3c080c230fbc33
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 2414301217
noncomputable def c3456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3ffcfc3330f8f3efcccc023334fcd03c40300cc00310c34f02
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  decide +kernel
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 8814301217
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cfff3f0ccc3e3cfbf333008ccd3f340f100c00310c34f02
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 1134621217
noncomputable def c3458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c3458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e30c8f3230fbc33
noncomputable def c3458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3458tl c3458tr
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3458t⟩
theorem c3458tl_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tl.values = true := by
  decide +kernel
theorem c3458tr_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tr.values = true := by
  decide +kernel
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3458tl c3458tr (by decide +kernel) c3458tl_closed c3458tr_closed
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 1134781217
noncomputable def c3459tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b5f05414d400000f2515000a001e494057c15053500007928a0400041505150000000060000000032810000a828a040004950515
noncomputable def c3459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15ea829b040029e4a83d2bda792a0f5af69e4a83d000aa82a0f4af6aa0a83d7b5f25414d405780f25357b5e03c94d5af6aa0a83d
noncomputable def c3459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23564977461) c3459tll c3459tlr
noncomputable def c3459trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb0541ea8002800048e2bda0002a79af68000a9e7b5e001db24af68007955015e7929b05ed79e4a6c1015e001db25af68007955
noncomputable def c3459trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eda80003832bda03c9ea9af680f27aa01520000e0daf6c9507aa6bdb0541ea8002c9507aa2bdb2541ea800280f27aa
noncomputable def c3459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753432594346) c3459trl c3459trr
noncomputable def c3459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119476225729) c3459tl c3459tr
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ca4a841503c94a8280038000), (unpackWindows 6 3 5 0x1ed780af6bda57b40028000), c3459t⟩
theorem c3459tll_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tll.values = true := by
  decide +kernel
theorem c3459tlr_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tlr.values = true := by
  decide +kernel
theorem c3459tl_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23564977461) c3459tll c3459tlr (by decide +kernel) c3459tll_closed c3459tlr_closed
theorem c3459trl_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459trl.values = true := by
  decide +kernel
theorem c3459trr_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459trr.values = true := by
  decide +kernel
theorem c3459tr_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753432594346) c3459trl c3459trr (by decide +kernel) c3459trl_closed c3459trr_closed
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119476225729) c3459tl c3459tr (by decide +kernel) c3459tl_closed c3459tr_closed
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 1134941217
noncomputable def c3460tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56b9ce7352b5ae739cd400000f0515000a001e094002b9ce73500007828a0400039ce5150000000060000000032810000e728a0400041ce515
noncomputable def c3460tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xad680f07356b5a03c1cd4ad69e0e7356b5a7839cd405680f07356b5b0739cd40029e0e735000b0739cd4056c1ce7352b5b0739cd40569e0e735
noncomputable def c3460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844346414901) c3460tll c3460tlr
noncomputable def c3460trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ad6b9ce6ba015b0739ae800280f06aa015ae739ae8ad6b9ce6ba6b5a0002678002b9ce6aa6b5a001e134002800048e2b5a0002678002c1ce6aa
noncomputable def c3460trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b660000e0c05680076c26b5a001db0805480003836b5a7839ae8ad680f06ba6b5b0739ae80569e0e6ba2b5a7839ae9ad680f06ba
noncomputable def c3460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744843175610) c3460trl c3460trr
noncomputable def c3460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744774203469) c3460tl c3460tr
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x781e0e839ce7380038000), (unpackWindows 5 3 5 0x35ad2b5a02b40028000), c3460t⟩
theorem c3460tll_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tll.values = true := by
  decide +kernel
theorem c3460tlr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tlr.values = true := by
  decide +kernel
theorem c3460tl_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844346414901) c3460tll c3460tlr (by decide +kernel) c3460tll_closed c3460tlr_closed
theorem c3460trl_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460trl.values = true := by
  decide +kernel
theorem c3460trr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460trr.values = true := by
  decide +kernel
theorem c3460tr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744843175610) c3460trl c3460trr (by decide +kernel) c3460trl_closed c3460trr_closed
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744774203469) c3460tl c3460tr (by decide +kernel) c3460tl_closed c3460tr_closed
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 1135101217
noncomputable def c3461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c8ccd3f340f100c00310c34f32
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3461t⟩
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  decide +kernel
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 1135421337
noncomputable def c3462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3cc8c3ef0ccfcd0c34ccd00c40300cc00cc03c4c32
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3462t⟩
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  decide +kernel
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 1135421397
noncomputable def c3463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3330f8f3e0cccc323334fcd03c403003300310c34f32
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3463t⟩
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  decide +kernel
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 1135421477
noncomputable def c3464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f3230fbc333f3430d333403100c00fc03c4c32
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3464t⟩
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  decide +kernel
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 2415741217
noncomputable def c3465tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xdd9ecab25000a001ec9769d8007b2500016558a04000000328100007b28a0400000f6515036939d9ea00da1e767a80368a9d9ea00da00f67a80000000060369c000018003696559ea00da00077d8
noncomputable def c3465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6aa7656d001b65595b40069e7656d6ed2000f784006aacfdd1001b3b3f745bb480f656d001a03bf7440002acab3500013b2acd40ddaa73b250377654ec940dd9e73b25037739cec940069ecfdd1
noncomputable def c3465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59459451685) c3465tll c3465tlr
noncomputable def c3465trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x548000383000aab2a368002ceca8da037739d92f80dd9e764be0376a9d92f80029eca8da037603d92f800280f68aa0376001d2f80005951696000a000123b69d800048e00007b45a580ddd9564be
noncomputable def c3465trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6ed2a9ce76dbb4ce739db6ed3654e76dbb4ceca9db6ed203ce76dbb49e739db6ed27b2a76c00680f6a476ed2001e76c006aacaa476ed2000307c0069ecaa47001b3b2a91dbb4aaca9db
noncomputable def c3465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354122658691) c3465trl c3465trr
noncomputable def c3465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1827104109) c3465tl c3465tr
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x139d953b1e76b2ac03da739aa733ce7654c079ceca55947b280038000), (unpackWindows 6 3 5 0xdded3b001adda40028000), c3465t⟩
theorem c3465tll_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465tll.values = true := by
  decide +kernel
theorem c3465tlr_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465tlr.values = true := by
  decide +kernel
theorem c3465tl_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59459451685) c3465tll c3465tlr (by decide +kernel) c3465tll_closed c3465tlr_closed
theorem c3465trl_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465trl.values = true := by
  decide +kernel
theorem c3465trr_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465trr.values = true := by
  decide +kernel
theorem c3465tr_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354122658691) c3465trl c3465trr (by decide +kernel) c3465trl_closed c3465trr_closed
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1827104109) c3465tl c3465tr (by decide +kernel) c3465tl_closed c3465tr_closed
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 15215741217
noncomputable def c3466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c3466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffcf3ffccc3f03fbc333cc8c3e3cfbf33
noncomputable def c3466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3466tl c3466tr
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3466t⟩
theorem c3466tl_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tl.values = true := by
  decide +kernel
theorem c3466tr_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tr.values = true := by
  decide +kernel
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3466tl c3466tr (by decide +kernel) c3466tl_closed c3466tr_closed
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 8815901217
noncomputable def c3467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcfc3330f8f3efcccc323334fcd03c40300cc00310c34f32
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3467t⟩
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  decide +kernel
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 3693029217
noncomputable def c3468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c703103c70f1c3c03f000c303003c33f0
noncomputable def c3468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cdc0370cdcfc4ff1ffc4ccd
noncomputable def c3468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3468tll c3468tlr
noncomputable def c3468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbc3e0cfb33e3c0bf02f008302cc08c3e
noncomputable def c3468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cff3ffcfc0ff0cccf3f3f8ffefffbcf3
noncomputable def c3468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3468trl c3468trr
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3468t⟩
theorem c3468tll_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tll.values = true := by
  decide +kernel
theorem c3468tlr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tlr.values = true := by
  decide +kernel
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3468tll c3468tlr (by decide +kernel) c3468tll_closed c3468tlr_closed
theorem c3468trl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468trl.values = true := by
  decide +kernel
theorem c3468trr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468trr.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3468trl c3468trr (by decide +kernel) c3468trl_closed c3468trr_closed
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 4973029217
noncomputable def c3469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc40cd0fc73f13fc73f003c70f000c00f00fc30f1
noncomputable def c3469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0b0020c0b302cf34fcd3337ccd0f37fcd
noncomputable def c3469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3469tll c3469tlr
noncomputable def c3469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8cfef3fb3fe3cfbf3e30f833eccfb0fe
noncomputable def c3469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf3fcfff3f0cccf3f3ccc0f
noncomputable def c3469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3469trl c3469trr
noncomputable def c3469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3469tl c3469tr
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3469t⟩
theorem c3469tll_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tll.values = true := by
  decide +kernel
theorem c3469tlr_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tlr.values = true := by
  decide +kernel
theorem c3469tl_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3469tll c3469tlr (by decide +kernel) c3469tll_closed c3469tlr_closed
theorem c3469trl_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469trl.values = true := by
  decide +kernel
theorem c3469trr_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469trr.values = true := by
  decide +kernel
theorem c3469tr_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3469trl c3469trr (by decide +kernel) c3469trl_closed c3469trr_closed
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3469tl c3469tr (by decide +kernel) c3469tl_closed c3469tr_closed
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 16493029217
noncomputable def c3470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf008fcdff37ccdf034ccd0f37cf103c4cf10fc0030c0c00f0f0c43f1
noncomputable def c3470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3fcccf3f3cfff33ffbf3e33f833e30fbc3e3cfbc33
noncomputable def c3470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c3470tl c3470tr
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3470t⟩
theorem c3470tl_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tl.values = true := by
  decide +kernel
theorem c3470tr_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tr.values = true := by
  decide +kernel
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c3470tl c3470tr (by decide +kernel) c3470tl_closed c3470tr_closed
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 17773029217
noncomputable def c3471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbc020c08fcdf3343cdff343f133c7cf10fc0030c0c00f003c4ccd
noncomputable def c3471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3fcccf3f3cfff3fffbcfe3ffbf3e0cf8f3e33fbc33
noncomputable def c3471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3471tl c3471tr
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3471t⟩
theorem c3471tl_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471tl.values = true := by
  decide +kernel
theorem c3471tr_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471tr.values = true := by
  decide +kernel
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3471tl c3471tr (by decide +kernel) c3471tl_closed c3471tr_closed
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 15213349217
noncomputable def c3472t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30c0fc00fe0c0f8033e3c0cc03cd03c0800f1000c0f0300c33403c2
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3472t⟩
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472t.values = true := by
  decide +kernel
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 1133829217
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccf3ef0cccf330f8fcd0c08ccd00c00f10f3433e
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 1134309217
noncomputable def c3474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff3300cfc3333cc33e0c08c3e0f3403003c4ccd3f34f3e
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  decide +kernel
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 4975429217
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03203cc80fcd00f3433cd0ff3400f100fc40cf0000c0f0f03ffc030cd
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f3fc3c33f30c3cc3cf30ffcc30fe0f3f8033ef3fc8303e03cf8f033
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 10095429217
noncomputable def c3476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f833e0cc83cd3f3403e0334c0d3c340f100c00f00fc4ccd
noncomputable def c3476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cff3ffcff0f33ccf33fcccc3333f8ffef0cfcf3
noncomputable def c3476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3476tl c3476tr
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3476t⟩
theorem c3476tl_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476tl.values = true := by
  decide +kernel
theorem c3476tr_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476tr.values = true := by
  decide +kernel
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3476tl c3476tr (by decide +kernel) c3476tl_closed c3476tr_closed
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 11375429217
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf8fcd0cc8c3e0fc4ccd00c00f003c43cd
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf33ffbc33fcccff3
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 12655429217
noncomputable def c3478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff833e0cc8c3e3cf8ccd0f340f100c00f00fc4fcd
noncomputable def c3478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c3478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3478tl c3478tr
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478tl_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tl.values = true := by
  decide +kernel
theorem c3478tr_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tr.values = true := by
  decide +kernel
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3478tl c3478tr (by decide +kernel) c3478tl_closed c3478tr_closed
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 15215429217
noncomputable def c3479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f8ffcd03cc80fcd00f3433cd0ff3430cd003c403f1fcfc00030fc0c00cf0fffc0f0cd
noncomputable def c3479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfff33c0fcf3f33f3cc33f30ffccf0f33c0cc30f30c3f8333e03cf83f3e0f3f83cf3
noncomputable def c3479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c3479tl c3479tr
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3479t⟩
theorem c3479tl_closed : every (GhostNGram.checkLocal c3479M c3479S 2) c3479tl.values = true := by
  decide +kernel
theorem c3479tr_closed : every (GhostNGram.checkLocal c3479M c3479S 2) c3479tr.values = true := by
  decide +kernel
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 2) c3479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c3479tl c3479tr (by decide +kernel) c3479tl_closed c3479tr_closed
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 19055429217
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf83323f37fcd30f8ccdf3340f100c00f00fc43cd
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfccf3f3cfc3333f8ffefcccff3
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 22895429217
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf8fcd0cc8c3e0fc4ccd00c00f003c43cd
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf33ffbc33fcccff3
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 24175429217
noncomputable def c3482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf8fcd0cc8c3e0fc4ccd00c00f003c43cd
noncomputable def c3482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf33ffbc33fcccff3
noncomputable def c3482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3482tl c3482tr
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3482t⟩
theorem c3482tl_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tl.values = true := by
  decide +kernel
theorem c3482tr_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tr.values = true := by
  decide +kernel
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3482tl c3482tr (by decide +kernel) c3482tl_closed c3482tr_closed
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
