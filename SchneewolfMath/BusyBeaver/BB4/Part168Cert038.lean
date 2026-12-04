import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2246M : Machine 4 := unpackMachine4 1033197377
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4ccf1003c4c33133cc4c0f1300c40ccc3333000cc000c00cf030330cc31
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c8033233f34cccd30f37303230334c30d33c34c00d30fc4cff1330340ccd
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3b3f0e0cc383c0ecf03b330e0c03b33f2cffcb30f2ccccb3f32cf3cb300e
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf3ccecc3383cceccf383c33
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 1033197397
noncomputable def c2247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc40ccc000c00cf000330c031
noncomputable def c2247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334c30d00fc4c00d33034cf0d
noncomputable def c2247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2247tll c2247tlr
noncomputable def c2247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcb3cf2ccfcb3f32cc0cb3c32ccccb30f2
noncomputable def c2247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc03330cccc30330f03830ce0f3383c33
noncomputable def c2247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2247trl c2247trr
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2247t⟩
theorem c2247tll_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tll.values = true := by
  decide +kernel
theorem c2247tlr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tlr.values = true := by
  decide +kernel
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2247tll c2247tlr (by decide +kernel) c2247tll_closed c2247tlr_closed
theorem c2247trl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247trl.values = true := by
  decide +kernel
theorem c2247trr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247trr.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2247trl c2247trr (by decide +kernel) c2247trl_closed c2247trr_closed
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 1033197477
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf33330cc38300ecc03b330e3033400f1303c4ccfc000c00cfc300c73032
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 1033197537
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3833333333730320c03800f103fc40cfc000c003f0300c4c0cd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 1033197557
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f34c0cd33334c30d30034cc0d33c3400f130cc4cf31300c40030003f00cfc330c403f1
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc3c330cccc3cce0f03830ce0c0cf3ff2cf3cb33f2cfccb3032cf0cb3332cc3c8300e
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 1033197577
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf383333cc0c803f20c0380ff130334c031000c00cfc003c4cccd
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 1033197597
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333340ff130334c031000c00ff0033f000f1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc33330fccc33ce33f3730320c0383fce
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 1097197217
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3334ccf130334c0f1000c0c031003c40cf1
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc330ecc0c8300ecc03b330e
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 1161197217
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303403f100034c00d30cc4cf31000c0c031330c400f1
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303233334c3cd33f34cf0d00c34c30d03c34c0cd
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0eccfcb3ff20c03b30f2ccccb3f32003cb3cf2
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc3c330cccc00330c3380cce0f3383033
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 8905197217
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd033c4ccf130334c031003c43330000c00330cccc0c0f1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033cc03f303fcc03330cccc330e0c03b300eccc3b3333
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 21705197217
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0cffcc0c8300e0cf380ff130334c031000c003f0003c4cccd
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 7689213397
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f303f730320c038c031003c4300c000c03030cc03000fd
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 20489213397
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccc300c730cccc03030cc0f3300cf00f3c030f0000c33030cc3c33cf0
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cce0c03830ce300fc03fd30ff4c33d00fc4c03d303f73032
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 7689213597
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c7333c300c400f1cccc3303c000c003300ccc0333c
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333c330eccc38c0cfcc0c8300e303f40cfd333f7300e
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 20489213597
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f1ccff03ffccfff3303ccc3f00ff0000c033f00ffc033fc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff0ff38c0ff30fff30320c0380ffd303f4c3fd33ff433ce
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 20489237337
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c4cccc300c400f1cccc0c0cc000c003300ccc00ccc
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcccfc330eccc3b303fcc0c8300e303f40cfd333f7300e
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 20489237377
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd033f4c0f1033c4ccf133330c031000c0c0cc0333000f1
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcccfc330eccc3b303fcccc8300ecc0c803320cccb300e
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 20489237537
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd33ff0c031003c4c0fc30ff00ff0000c033f00ffc00ffc
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc33ce0ff3b303203ff4cffd0c03b303f
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 20489237577
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd03fc4c0fd30ff4cffc300c4c3fc000c0c0fc03ff000f1
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc33ce0ff383ff20cfc80ff20c03b303f
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 9253217
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fce0c03833ce33ff4c3fd03ff7303203fc4c031003c40ff0000c033f00ffc0c0fd
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 73277237
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fd30c83c3c3c703103c40cc00c000cc3300fd
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 73277257
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c40f1c3c70cc00c000c0330031
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c3c3f4c32303b0c3
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 73277277
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3003b0fd30c8c0ec3c703103c70cc00c00cc00c40fd
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 73277337
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf133330c031003c400cc303303330000c00330cccc00ccc
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c330eccc3803c3cc0c8300e303f40cfd333f7300e
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 73277377
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f40cfd303c40cf1333c4cccc300c4c0cc000c000cc0333000f1
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c330eccc3803c3cccc8300ecc0c803320cccb300e
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 73277397
noncomputable def c2271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103330ccc0c70f000c303003c300c
noncomputable def c2271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7ff1c0f73f133c7cf10fc4ff1
noncomputable def c2271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2271tll c2271tlr
noncomputable def c2271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03f00ccce30c8c0ef03bcce
noncomputable def c2271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fcc33c0ff03330c3c3
noncomputable def c2271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c2271trl c2271trr
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2271t⟩
theorem c2271tll_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tll.values = true := by
  decide +kernel
theorem c2271tlr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tlr.values = true := by
  decide +kernel
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2271tll c2271tlr (by decide +kernel) c2271tll_closed c2271tlr_closed
theorem c2271trl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trl.values = true := by
  decide +kernel
theorem c2271trr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trr.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c2271trl c2271trr (by decide +kernel) c2271trl_closed c2271trr_closed
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 73277477
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f4c320f0c0f1c3c70fc00c00fcc0c40fd
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 73277537
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c4c3fc03ff0cffc0ffc0c0fc000c033f003fc003fc
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0c33ce0ff3833c333ff73032303f4c3fd03ff4300e
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 73277557
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c40fc00c303cc3f30f1
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0fc0e3338c3203f70fd303bcce
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 73277577
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff4c031003c40ff130ff00ffc000c0c0fc00ff0cffc
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0c33ce0ff3833c303fc83ff233ff730320cfc8300e
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 73277597
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f4c320f0c0f1c3c70fc00c00fcc0c40fd
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 137277217
noncomputable def c2277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0cc3230383c3c3c40fd00c303103c70fd
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2277t⟩
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  decide +kernel
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 201277217
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200f40fdc3f40f100c0031c0c70f1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c330380cec33b0c3
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 7945277217
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f4ccfd033c4ccf1303f4c031003c43330000c00330cccc0c0f1
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f33c30033cc0cfccc3803c30c03b300e0cc3833c3
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 20745277217
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd33ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff0cf0c0fc30c03833ce0ff383fc3
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 393277237
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0cf0cc0fdcc0c8300e300c400f1000c003f003c300ff1
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 393277257
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30cf0c300e303f730320c33800f100fc40f0c000c0030c300c4c03d
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 393277277
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0cf0f303200fc8300e003c40ff1000c00f0c300c4c0fd
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 393277297
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15009d9990b5402766642d5077d9992b54027a5b0015077d9992b541df6664015009e96c0b541dfa5b0ad5077e96c00001dfa5b0000000006000001df6614015077e96c0b54027a5b0
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16b3d2ea84b5acf4baa1ad6afd2ea8405abf4baa12d6afd2ea84002cf4baa14660000267405400077954660001de54000000328101500000a0519800002810000fd2ca04002bf4baa1
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977488660068) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a09e90b8b5a827a42e2d6a77e90b80029dfa42e016a77e90bab5a9dfa42ecc0a0000e0ab540013ce92a0a0000e0ab5400efce9015003bf3a4b5400efce92d50004f3a4002800040e
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa860013d5baa18004f56ca8600efd5baa32004ed0c00600efd5baa1803bf56ca8c80efb43aa3203bed0ea8c800084e2a32001e0faa8c800783e000a03bec8ca8c8013b43
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979233506350) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979314055841) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13d1dfa002603bc0038000), (unpackWindows 11 3 5 0x15464a8cd6b52d6a02d519856a82d5002a00028000), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977488660068) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979233506350) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979314055841) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 393277337
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd33cc400f1303f4c031000c00c3003c30cc31
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c0383c0e0cf0f33f2cc0cb3c32cfccb3ff2
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 393277377
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd003c4c0fd333f4cc31000c00f0c300c4cf31
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c0383c0e0cf0f33f2030cb3c32cfccb3ff2
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 393277397
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd003c4c0fd333f4cc31000c00f0c300c4cf31
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30f0380c030cf0f3ff2cf0cb3f32ccfc8300e
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 393277437
noncomputable def c2288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccfc03ff0cffc330f0000c00f300c3c033f0
noncomputable def c2288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4c3f133fc400f103cf0cf3c300c40cf1
noncomputable def c2288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c2288tll c2288tlr
noncomputable def c2288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338300e0fc38cffd00ff4c3fd03ff73032
noncomputable def c2288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c2288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2288trl c2288trr
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2288t⟩
theorem c2288tll_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tll.values = true := by
  decide +kernel
theorem c2288tlr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tlr.values = true := by
  decide +kernel
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c2288tll c2288tlr (by decide +kernel) c2288tll_closed c2288tlr_closed
theorem c2288trl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288trl.values = true := by
  decide +kernel
theorem c2288trr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288trr.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2288trl c2288trr (by decide +kernel) c2288trl_closed c2288trr_closed
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 393277457
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c433f1003c4c031f00c4f0f13fcf00f3c0fcf0f33c000c0333cfccf3ff3c
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0ff3c3fc30ff0ce3c30c33c3fc03b30320c038c0fdfcfc7c03df03f4f0ce
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 393277477
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf133cf0c031003c4c33c000c00f3000cf00f3c
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c80ffd33ff403fd33fc4c03d303f4c3fd
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338300e0fc383ff2cc3c833f2ccfcb3ff2
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 393277497
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f30320c03800f1000c00f3c300c4c0fd
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 393277537
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c403f1300f40f3c000c00cf000cf0c031
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30f30c30ce303f730320c0383cce
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 393277557
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x159800002810000000ca04b5502766e4ad5409d9b9005400002812d5477d9b92b551df66e4000000006000001df6694015477d9b9005502766e4
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5acecdaa9ad6b3b36aa6b5abecdaa9000b3b36aa405acecdaa9000afb36aa405abecdaa90150001de55598000779556600002674b5abecdaa9
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65852033) c2293tll c2293tlr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5a9df6536ad6a77d94d8002800040e000a77d94d805a9df6536ad54004f364a8280003822d5403bf366b5500efcd92d54004f3673028000382
noncomputable def c2293trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaab2004ed0caac80efb43aab203bed0caac8013b43aab2001e0faaac800084e2d6a09d94dab5a82765362ab2001e0f800280efb23
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24295990582) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817995993) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13b1df6002603bc0038000), (unpackWindows 12 3 5 0xaab25566b5a96b5016aacc2b5516aa015402a00028000), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65852033) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  decide +kernel
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24295990582) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817995993) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 393277577
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d00fc4c03d30cf4c031000c0033c03cf000f1
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30f30c30cecc0c80cf20c0383cce
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 393277597
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f4c33d33cf4c3f1033c4ccf1300f400f133cf0c03130cf0003000cc0033c03cf0c0f1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c3cf30c33c30330c30c3cc30c3cc3cc3383f0ecfc38330e0c03b300eccc3b3cce
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 457277217
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd03cf4c0fd00ff40f31000c0c03100cc400f1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc30cf0c3ff20c3c83cf20cfc8300e
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 521277217
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30cf0c0f0e0c038030e0c338c03d303f400f1000c0c03100fc73032
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 1865277217
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ccc40f1c3c43f000c033003c3031
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2cff4c323ccb0fdc0f733d03f43fd
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cfce3038f0e3338003
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cfc3330c3c3cf0c00f
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 8265277217
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd003c4c0fd333f4cc31000c00c30300c4cf31
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03833c30ff0f3ff2cf0cb3f32ccfc8300e
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 14665277217
noncomputable def c2300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c733103c4cf000c0c303cc0ff0
noncomputable def c2300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2cff4c323ccb0fdc0f733d03f43fd
noncomputable def c2300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2300tll c2300tlr
noncomputable def c2300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cfce3038f0e3338003
noncomputable def c2300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcfc3330c3c3cf0c03f
noncomputable def c2300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2300trl c2300trr
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2300t⟩
theorem c2300tll_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tll.values = true := by
  decide +kernel
theorem c2300tlr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tlr.values = true := by
  decide +kernel
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2300tll c2300tlr (by decide +kernel) c2300tll_closed c2300tlr_closed
theorem c2300trl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trl.values = true := by
  decide +kernel
theorem c2300trr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trr.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2300trl c2300trr (by decide +kernel) c2300trl_closed c2300trr_closed
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 21065277217
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300f4c33d33cf400f1000c00cf0300c403f1
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33c300cfc30c30c03830ce0f3383cc3
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 713277237
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3303b0fd30c83f3c3c703103c4ccc00c300cf3300fd
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 713277257
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf330c8c0e33cc3f3
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 713277277
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0e30cb00e0fcc0fd03c70f100c40303333cccc0c70fd
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 713277337
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0fd30cc4c031330c4cf313cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30c03b33f2cffc83c0ecc3cb3332cfccb303230ff4cffdcf0cb3cf2
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 713277377
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf30e303830e3c3b0fdc3c40fdc0c40303333ccc03c4c32
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 713277477
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f038c3230383f303f40f1c3c7cfc00c0cfcc0c70fd
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 713277537
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ffc3fff0c0310cff0f3fc000c00ff03c3f00ffc
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30cf383fce0cfcf3032303f4c3fd33ff4300e
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 713277577
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3ce30383ce3f3b0fdc3c40fdc0c403033f3cfc03c4c32
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 841277217
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03f70fd30cb0f100c303103c703d
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3333bcce33cc3f3
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 1033277237
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0cfcc00f1303f7303200f300fcc000c0000c00330c031
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 1033277257
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd03fc4c0fd00ff4c031000c00ff003f3000f1
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730320c0383fce
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 1033277277
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff400fd303f403fd300c400f1000c00ff003f300ff1
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcc0ff30cf380fcecc0c8300e00f383fce
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 1033277337
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc03f30cfcccfcc00ff0000c00f300fcc003cc
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd33cf4c0fd033f4cff1033c4c3f103fc4c03d
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcecf33833ceccf383f0e33ff730320c03b30ce
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 1033277357
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd300c40f31000c00ff003f3000f1
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc300ecc0c833f20ffc833ce
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 1033277377
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc4c031003c40cf130f300fcc000c00ff000f30cfcc
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032333f4c3fd33ff4c0fd33fc4c03d33cf40cfd
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcecf33833ceccf383f0e0fccb3f320c03b30ce
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 1033277397
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d003c403f1300f40fcc000c00cf000f30c031
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc30f30f3cc3ccecc0c8300e0c3380f33
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 1033277477
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3cc0c8300e0cf3800f1000c00ffc300c4c0fd
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 1033277537
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30ff3833f30c038cffdcc0c833ce303f400f103fc40ffc000c00ff0300c4c3fd
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 1033277557
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30cf3b30320c0383fce30ff40ff1303f4c031000c00ffc003c4cffd
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 1033277577
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30ff3833f30c03b303203fc833ce30ff40ff1303f4c031000c00ffc003c4cffd
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 1033277597
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc33cecc0c8300e0ff38c3fd03fc4c0fd300c4003003fc00ffc003c4cffd
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 1097277217
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff30cf3b30320c0383fce03ff4c0fd30ff400f1000c0c03103fc4cffd
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 1161277217
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff40ff1000c0c031003c4c0fd
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc0fce03fc8300e0cf383fce
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 8905277217
noncomputable def c2325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc73f30000c00f300fcc0c031
noncomputable def c2325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cffdcc0c8ccfd33cf4c0fd033f4c3fd
noncomputable def c2325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2325tll c2325tlr
noncomputable def c2325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3cc3cf3cf3cf3fcecc33b3cceccf3830f3
noncomputable def c2325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3f3ff3ccfcc0ff30ffcc03cf
noncomputable def c2325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2325trl c2325trr
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2325t⟩
theorem c2325tll_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tll.values = true := by
  decide +kernel
theorem c2325tlr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tlr.values = true := by
  decide +kernel
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2325tll c2325tlr (by decide +kernel) c2325tll_closed c2325tlr_closed
theorem c2325trl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trl.values = true := by
  decide +kernel
theorem c2325trr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trr.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2325trl c2325trr (by decide +kernel) c2325trl_closed c2325trr_closed
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 21705277217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0cfcc3ff30cf3b30320c0383fce30ff40ff1303f4c031000c00ff0003c4cffd
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 393317217
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc338003f038c3230380cef3c70f133c703100c303003c400d
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 8265317217
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d28e50e0154001d858aa280003822a988852574aa6621495d000a000143800051c32812a980002474055000028100000000600000528e1800000000ca040554294db9
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14c90110c5353250c4314caa6221884b01550c428ccaa6000884b2a99886212c002a214a2b000b88528ad4c900004032ab78852f48055429766e00010a51c5c0550110a33
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733804055506) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x310c22188529885110a431002214a380040000), (unpackWindows 4 3 5 0x2a9802a80028000), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733804055506) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 21065317217
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550007616000b0a3d438002d28f50e2a8a0000e080555a14c3d01550a530f4002800050e2a98000247400000032810001478ca04000528f18000000000600000428f18001540000a040552214c3d
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5542968630154885a18c0555a168632ab08852d4caac42d0b532ab14b42d4caac5a14b532a98002212c002a214a2b015404428cc002c2d0a2b00016851e5c0004294797000b4b428acaac0110b53
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428345062403) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4296b42c885a14a5a1444294b421680110a51f0a3c0040000), (unpackWindows 4 3 5 0x2a9802a80028000), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428345062403) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 4553317217
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203c83cd03370cd00c80f1c3c403100c0c30c0c400d
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0330f3b3ce003cc0e0338ff20fcb3f2003b0ce
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 10953317217
noncomputable def c2331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400cdc033403cd003c700f1000c03030300c7000d
noncomputable def c2331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2c3cc800f2c03cb0332c00cb303200cc80f32
noncomputable def c2331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2331tll c2331tlr
noncomputable def c2331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc80ff2c3fc8cff2c0fc8c3f2c33c8ccf200fc833f2
noncomputable def c2331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0033c0ccf00f3c0033303380fcec3f38000f
noncomputable def c2331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2331trl c2331trr
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c2331t⟩
theorem c2331tll_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tll.values = true := by
  decide +kernel
theorem c2331tlr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tlr.values = true := by
  decide +kernel
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2331tll c2331tlr (by decide +kernel) c2331tll_closed c2331tlr_closed
theorem c2331trl_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331trl.values = true := by
  decide +kernel
theorem c2331trr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331trr.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2331trl c2331trr (by decide +kernel) c2331trl_closed c2331trr_closed
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 21193317217
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff0ce333bcce30c8c0ec0340cdc3340ce
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 23753317217
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c3343cd30cb0f1003703100c0c3003c40cd
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fff3ce00cc03f033b0cecfc8ff230383ce
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
