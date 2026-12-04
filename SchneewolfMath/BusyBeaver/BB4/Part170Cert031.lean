import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2307M : Machine 4 := unpackMachine4 14862069217
noncomputable def c2307tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303310ffc3303100cc43cf0000c030300c3c033f0
noncomputable def c2307tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43f31cfcc70f310ccc7333103cc4cf31
noncomputable def c2307tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2307tlll c2307tllr
noncomputable def c2307tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf4333dcccf7033d0c0f7303d00cf4c33d
noncomputable def c2307tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff403fdc0ff400fd33cf43f3dcfcf700fd
noncomputable def c2307tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200509) c2307tlrl c2307tlrr
noncomputable def c2307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2307tll c2307tlr
noncomputable def c2307trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc2c3308ccc20f308f0c23c00830c2cc3080cc2
noncomputable def c2307trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f08f3c203f0833c200f0b03c230f0b33c2
noncomputable def c2307trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c2307trll c2307trlr
noncomputable def c2307trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333b00ce30338300e0ff0b3fc23ff0800ce
noncomputable def c2307trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff033f03cff003f33338c033000fc033f
noncomputable def c2307trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c2307trrl c2307trrr
noncomputable def c2307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c2307trl c2307trr
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c2307t⟩
theorem c2307tlll_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tlll.values = true := by
  decide +kernel
theorem c2307tllr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tllr.values = true := by
  decide +kernel
theorem c2307tll_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2307tlll c2307tllr (by decide +kernel) c2307tlll_closed c2307tllr_closed
theorem c2307tlrl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tlrl.values = true := by
  decide +kernel
theorem c2307tlrr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tlrr.values = true := by
  decide +kernel
theorem c2307tlr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200509) c2307tlrl c2307tlrr (by decide +kernel) c2307tlrl_closed c2307tlrr_closed
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2307tll c2307tlr (by decide +kernel) c2307tll_closed c2307tlr_closed
theorem c2307trll_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trll.values = true := by
  decide +kernel
theorem c2307trlr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trlr.values = true := by
  decide +kernel
theorem c2307trl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c2307trll c2307trlr (by decide +kernel) c2307trll_closed c2307trlr_closed
theorem c2307trrl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trrl.values = true := by
  decide +kernel
theorem c2307trrr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trrr.values = true := by
  decide +kernel
theorem c2307trr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c2307trrl c2307trrr (by decide +kernel) c2307trrl_closed c2307trrr_closed
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c2307trl c2307trr (by decide +kernel) c2307trl_closed c2307trr_closed
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 8462077217
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e516950012d945ed40003e432812a920019a540003651695000b17ca2a0aa480002810000000060000045f2180000a66ca2a00000003281
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x554a2facb015528be55c0004a2d4830154033649c0004a2f927000a0001438002c5f250e2aaad945ef4aaabe517bd524a0000c080550000483
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1273305013) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8be466c9f28b651945e03340030000), (unpackWindows 4 3 5 0x15455240028000), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1273305013) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 21262077217
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3eb16950012d9c5ed40003e632812a920019a540003671695000b17d62a0aa480002810000000060000045f3180000a66ce2a00000003281
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x554e2facf015558beb3c05500cd9a7000138be69c000562f9a70154000120c0004e2d483524a0000c08002800050e000b17cd438000562d483
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1273698229) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22fac5f33366fac5b38d62f9c5e03340030000), (unpackWindows 4 3 5 0x15455240028000), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1273698229) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 8462245237
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc02303b03330c40f100c000cc0330f1
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 8462245257
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f1c03c4c0f1cc0c40031c00c400f130030000cc0030c030000c30030f00c3c00c
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300fc003c300ff00cff00e300cc000fcc038f0020c03bf0f1cc3c4f0f10c008f00e
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 8462245277
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc0ff008c0e00cc0f1c3c700c00c000c30c4002
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 8462245297
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033303fc02303803330c40f100c000cc0330f1
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 8462245357
noncomputable def c2314t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f300f300ccf0020c038000f003c43031cc0c4c00c000c0000c000c43002
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c2314t⟩
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  decide +kernel
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 8462245377
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14928000302000a000143800049c32812aae6752324aabb1d48c90154e63a970aa4800028100000000600000524e1800154033a8900000003281
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aaec731d1c0003a927170154ea4aeecaab99cc74755e2e6399480550000483000a67524a8002b1d492a55e20339948aa48006717
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757392654) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x18ea19d475254939cc700ce639867300030000), (unpackWindows 5 3 5 0x1557015455240028000), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757392654) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 8462245397
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04055528e95c2a920000a040029a8e944000000006000003a4e1800154033a490002d28e944
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xae9394394928000302000a0001438058d28e6c901620339b240589a8e6c92aae6a39b24aabd28e6c9
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77345409) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a920019c5d576d294a3a0154000120d5769a94a3a2c5a03528e957680d4a3a2c5a6a528e8b16d294a3a
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x155474aeec058d2947372aaf4a51cdc0589a94737000a674a2ac002d1d28ab01620351cdcaab9a94737
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85796631) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761954069050) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x294a1a9401a9474a9471a8e749c03380030000), (unpackWindows 6 3 5 0xaab80b1015455240028000), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77345409) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85796631) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761954069050) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 8462245457
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc02303b03330c40f100c003cc0f30f1
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 8462245497
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303f033f008c0e30cc0f130c7c3130f003000f303cf0f30f1
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 8462245557
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1003c430f1cc3c7c03c000c0003c300f33031
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03fc0330c03ff00e3c008300e3c038c033
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 8462245577
noncomputable def c2320tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49c3281bc59593ab70aa480002810000000ca06f1600ceadc00000000600000564e1800154033aa90055564eadc
noncomputable def c2320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb59394399788000302000a000143a2cbc9d58c92aae67563262cb99d58c92aaf27563254928000302
noncomputable def c2320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2391088826521) c2320tll c2320tlr
noncomputable def c2320trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1978d64e65655e2033995997880ce65655e35939959578c9d5932000b27564a957899d593265e267564c9978c9d5932
noncomputable def c2320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b2eeac9d1e2cb80067472aaeeac9d1c0553ab2bbb2a920019c5c0003ab2717bc58001aeeef163ab2bbb
noncomputable def c2320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014915) c2320trl c2320trr
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698177834) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x12754ceabab2ac9c03380030000), (unpackWindows 9 3 5 0x45972aaecbc5578de2c015455240028000), c2320t⟩
theorem c2320tll_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tll.values = true := by
  decide +kernel
theorem c2320tlr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tlr.values = true := by
  decide +kernel
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2391088826521) c2320tll c2320tlr (by decide +kernel) c2320tll_closed c2320tlr_closed
theorem c2320trl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trl.values = true := by
  decide +kernel
theorem c2320trr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trr.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014915) c2320trl c2320trr (by decide +kernel) c2320trl_closed c2320trr_closed
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698177834) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 9742373217
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb8742aa4002de70aa90000ebcda540003b0e69500013c39a5405500ceba50000e68ca04aa480002810000000ca040005e6d1800000000060000061cd180000a675e6a00004da3281
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e1d8757000b79e1d5c0554f0e8372a920019c5c0553b0e8370154ebce0dc05acf0ec42016aebcf108002de6d50e000a0001438002e1cd50e016aec3b1080550000483
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1413715329794) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x179e30ec19d775e73c39d8700cebcdb87340030000), (unpackWindows 4 3 5 0x15455240028000), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1413715329794) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 14862309217
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008c0d33340f100c3c3030c70f1
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03303cf30ec038c0e0c38033
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 14862317217
noncomputable def c2323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc400f13c3c7f0f10c3c330f0000c330303c0c33031
noncomputable def c2323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00200f34c3cdf0f3430cdfcfc4c0cdf033730cd
noncomputable def c2323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2323tll c2323tlr
noncomputable def c2323trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf33333cccff333300cfc033fc038f0cefc3383333
noncomputable def c2323trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33fcc0fc033f30cffc03fcfcccff33ffccc303f
noncomputable def c2323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2323trl c2323trr
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2323t⟩
theorem c2323tll_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tll.values = true := by
  decide +kernel
theorem c2323tlr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tlr.values = true := by
  decide +kernel
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2323tll c2323tlr (by decide +kernel) c2323tll_closed c2323tlr_closed
theorem c2323trl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323trl.values = true := by
  decide +kernel
theorem c2323trr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323trr.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2323trl c2323trr (by decide +kernel) c2323trl_closed c2323trr_closed
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 21262245237
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330ff0f1f008c0ec330c3100c000c03300f1
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 21262245277
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc3f0038c0e00cc0f1c3c70cc00c00cc30c7c02
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 21262245397
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0020c03830f13c3c7f0f1f03333031000c000cc3033000f1
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fcf333fcccc303f00ccc3333fc038c033f00cf3333
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 21262245477
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc02303b03330c40f100c00fcc3f30f1
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 21262245497
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc02303b03330c40f100c00fcc3f30f1
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 23822245217
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00efc03bc0c200308c0c20c038f0f1fc3c400f1000c330310c3c4f002
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fc003f3cccff333c00fc03330ccccc0333033bc0cef00cf3333
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 21262597217
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334ff1ffc43f103c70f1cfc7ff0cfc0ff0f3c0030f0c0cf00fc0c31
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fff3b03303ffcce3038cceff343cdcf34fcdf0c8fce
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 782613257
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033f3370f13337c3230c4f0cfc3030c00c3c30cc300f1
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 782613277
noncomputable def c2332tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x571191f3825265c45c44a0e899711711283a26400dc44a19299003711282526400dc44a19299711711283a26400002831929900000a0c25264000028319287000003000000000000c009147000003000000247d40c00538900371214
noncomputable def c2332tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x539190c89b0e8990000d77016139170c89b0584e0dc3226c86138370c89b2184e45c3226c16139c44c89b0584e0033226c8613800cc89b0e89971170a443a26400dc2911929971170a4414e25c45c4522184e7113226c
noncomputable def c2332tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442660807969348) c2332tlll c2332tllr
noncomputable def c2332tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14e240000140400000000c5013a26437115e40584e457711888613915dc4620e89945c457908613835dc4620014e0d7711881613835dc4620584e711711883a26517115dc0014e7117118886139c45c4620014e45771188
noncomputable def c2332tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x16185771184e618615dc4613900015771184e4586145c4613986185171184e401615dc4613900015171184e6264a0000dc1d0053917119094a64a0000dc1d00001191f5054e2450000dc1d4992800037074016145c46139
noncomputable def c2332tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2101396737) c2332tlrl c2332tlrr
noncomputable def c2332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 255744058611568) c2332tll c2332tlr
noncomputable def c2332trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8992917117194e25245c45c65299291711719453a20dc45c6584e8837117195264a45c45c658992837117194a64a0dc45c654992837117196139b0dc44c5d84e6dc45c3116139b0000cc5d84e6d17113174e2520dc45c65
noncomputable def c2332trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x84e88000364ca13a20dc459320001400003839264a000007028992800001c08000591f50e0e3891400001c0a13a27115dc6514e6dc46431f613a20035dc6584e891711719453a20035dc6514e89c4577194a64a00000702
noncomputable def c2332trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91956420303973) c2332trll c2332trlr
noncomputable def c2332trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x29928000365ca264a0000d9721618515dc391a18610d770e460058515dc391a186145770e460058435dc3918586171170e4686185c45c391853a27119193284e8800dc64ca13a27117193200585c45c391858610d770e46
noncomputable def c2332trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x16139c4576dce184e7115db731613800d76dcc584e45c45b738613917116dce184e0035db731613837116dcc014e0000090300539191f6d4ca64a45c4597229928371165ca264a0dc4597289929171165ca184e0dc45b73
noncomputable def c2332trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 248841815251314) c2332trrl c2332trrr
noncomputable def c2332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584537629546802) c2332trl c2332trr
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584506397887557) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1c4644647d15dc0d771c45c00371c4570035e47d445c4437110000c0000), (unpackWindows 19 3 6 0x213a214e8a18611618401613a264949964a64e25286138584e0053a264a49928a64a14e24e245000140000), c2332t⟩
theorem c2332tlll_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tlll.values = true := by
  decide +kernel
theorem c2332tllr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tllr.values = true := by
  decide +kernel
theorem c2332tll_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442660807969348) c2332tlll c2332tllr (by decide +kernel) c2332tlll_closed c2332tllr_closed
theorem c2332tlrl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tlrl.values = true := by
  decide +kernel
theorem c2332tlrr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tlrr.values = true := by
  decide +kernel
theorem c2332tlr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2101396737) c2332tlrl c2332tlrr (by decide +kernel) c2332tlrl_closed c2332tlrr_closed
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 255744058611568) c2332tll c2332tlr (by decide +kernel) c2332tll_closed c2332tlr_closed
theorem c2332trll_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trll.values = true := by
  decide +kernel
theorem c2332trlr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trlr.values = true := by
  decide +kernel
theorem c2332trl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91956420303973) c2332trll c2332trlr (by decide +kernel) c2332trll_closed c2332trlr_closed
theorem c2332trrl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trrl.values = true := by
  decide +kernel
theorem c2332trrr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trrr.values = true := by
  decide +kernel
theorem c2332trr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 248841815251314) c2332trrl c2332trrr (by decide +kernel) c2332trrl_closed c2332trrr_closed
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584537629546802) c2332trl c2332trr (by decide +kernel) c2332trl_closed c2332trr_closed
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584506397887557) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 782613297
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0cfc30c31c03030c00c3c30003330c
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cfc323034ccdf334c0e
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 782613337
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xac480002810000000ca04002d1d8bb00158ac2b1300563b0ac4c2b1201d1c500560e8ec2400000000601253800018000018bc0600002e158bb0
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x562b179c30158ec5e70c002800060e000b8bc183805600004832b278561574ac9d1d855d0000ac5e0540003b17815624a000e8758928000382
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98579073) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x147630ac3b17562e01d31780e8e7614ac280018000), (unpackWindows 5 3 5 0xac2b12c4940028000), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98579073) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 782613357
noncomputable def c2335tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14e7c02a05930539fa0a8164c7d374000029105955816a1b300001605a88ce1f4dd816a0a447d374000044a1f4dd00000a0c14e2400e058500000816603000000000000c009147000003000000288d80c01f4dd816a1128
noncomputable def c2335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x16832694e401655a86e055389140003807400006e059815000016a236054014e0e05a82500001660314045389000005010000000031404014e5a83267c14e7e84605931f4dd816a0a6c0001686e05a5000008d80c501
noncomputable def c2335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91942383261260) c2335tll c2335tlr
noncomputable def c2335trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3891400001c08000500000e0e005391816a1f4e7d35a84607500538a816a1f4539f816a0c8d39f4d6a0a81d4539fa1b8135939f4c000a81d4539f0118135914e7c02a04d64539fa0a8135914e7e84604d64e7d300046075
noncomputable def c2335trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x539b8167d8c014e5a88df6300538a8167d8c014e000009030053838167d8c014e46059f6339f4d6a1b7608e7d300045d8239f4d6a117608e7d300029d820001688d83838e7d30000dd8239f4d6a0a760801655a83159a
noncomputable def c2335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23645785614) c2335trl c2335trr
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91942368580441) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 6 0x816a16a23a1b8284600118282a000a8000e05a86e88d881661b81646058a8160e0596a11000456a0c5a828000a0000c0000), (unpackWindows 8 3 6 0x594539f39f4c014e14e24e245000140000), c2335t⟩
theorem c2335tll_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tll.values = true := by
  decide +kernel
theorem c2335tlr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tlr.values = true := by
  decide +kernel
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91942383261260) c2335tll c2335tlr (by decide +kernel) c2335tll_closed c2335tlr_closed
theorem c2335trl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335trl.values = true := by
  decide +kernel
theorem c2335trr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335trr.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23645785614) c2335trl c2335trr (by decide +kernel) c2335trl_closed c2335trr_closed
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91942368580441) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 782613377
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cb00f10c3c4f0cdccc333031000c3f0300cc3000f1
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333300cfc03300ccccc0e3c0380c0ec303bcc0e
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 782613437
noncomputable def c2337tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c33cf00fcc33f30cc3c03330cccc3f030000c3303000cc00f30
noncomputable def c2337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf330310ccf3333c03cf0c03c330f03ff00cfc333f0cffc0c33c
noncomputable def c2337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c2337tll c2337tlr
noncomputable def c2337trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3433cd03334cccdcf334c0cdcc337330d033c7300dcfc34f0cd
noncomputable def c2337trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff3300ccc0f3333cc300e0cc3b3fcd03f34cfcd3c0c83f0e
noncomputable def c2337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2337trl c2337trr
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c2337t⟩
theorem c2337tll_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tll.values = true := by
  decide +kernel
theorem c2337tlr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tlr.values = true := by
  decide +kernel
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c2337tll c2337tlr (by decide +kernel) c2337tll_closed c2337tlr_closed
theorem c2337trl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trl.values = true := by
  decide +kernel
theorem c2337trr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trr.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2337trl c2337trr (by decide +kernel) c2337trl_closed c2337trr_closed
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 782613457
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c30c733c00c3c300cf0f3c
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef03bccd33c7cf13337c32
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 782613477
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3cfcf033c00c3c30f0f333c
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2303bc32c3c4ccdf334cf2
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 782613497
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0c31f0f033c00c3c3030f333c
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3f337c32c3c7c0d3334c0e
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 782613537
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xac480002810000000ca04002d1f9bb00158acab3300563f2accc2b1201d1e500560e8fca400000000601253800018000019bc0600002e559bb0
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x562b379c30158fcde70c002800060e000b9bc183805600004832b279565574ac9d1f955d0000acde0540003f37815624a000e8758928000382
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98579073) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x147e72acbf37566e01d33780e8f7e54aca80018000), (unpackWindows 5 3 5 0xac2b12c4940028000), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98579073) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 782613557
noncomputable def c2342tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x539180a7d71754e00029f5c00531180a7d71755d61181b385d57524606ce0015d61181b3874e5e06d24550000561181b3014c2400d84451d397003611140000206d20c000000000003002451c00000c017147000003000000206d24450015d49181b38
noncomputable def c2342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x574e6d24605d00016029f74e4e5d580a7dd3900016029f74c4e5c50000d81d0053036118094e5d500a7dd3900001181b485400006d24450154e5c0000283400000000c50114c2400001405d3970000050100001b4831404c2450000d81d
noncomputable def c2342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 410454019186524) c2342tll c2342tlr
noncomputable def c2342trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1606d23038e5c5000007020001400003039d3970d84558139755181b49d5d3976d2455813091400001c09539761180a6d14c5d846029b4539761180a6d14e5d246029b4574e0d84605d55d3836118174531749180a6d54e5d246029b400054606d275
noncomputable def c2342trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1754e0000d76300539181b5d2d754e4606d74b55d3984605cad574e4918172b15d3984605cac014c4606d74b55d3800005cad755d46028e7e005300000240d755d00028e7e3975606d23918e5d500360e4600575180a39f8574e4918172b
noncomputable def c2342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23650930246) c2342trl c2342trr
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 377469326876765) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x1846049181181b0036206d20d845b49146028000a0000c0000), (unpackWindows 14 3 6 0x5d574015d74e5ce5d555d38574e5d538014e00530530939714c245000140000), c2342t⟩
theorem c2342tll_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tll.values = true := by
  decide +kernel
theorem c2342tlr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlr.values = true := by
  decide +kernel
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 410454019186524) c2342tll c2342tlr (by decide +kernel) c2342tll_closed c2342tlr_closed
theorem c2342trl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trl.values = true := by
  decide +kernel
theorem c2342trr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trr.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23650930246) c2342trl c2342trr (by decide +kernel) c2342trl_closed c2342trr_closed
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 377469326876765) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 782621217
noncomputable def c2343tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58bdef7c82d62f7c9ec0058c9f27b02d6327c9ec0b5880727b0000000006012538000180016201c9ec0058bdf27b0
noncomputable def c2343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3df26150000f930a040003e4c6152a9201c985400000032810162393df20058be4f7c82a920000a04000498c281
noncomputable def c2343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23834064840) c2343tll c2343tlr
noncomputable def c2343trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5abe4f945000a393e51405a8e4f945000af93e514002bdef945524a000e4740550e4cb25000b265aaa4002c9ef945
noncomputable def c2343trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000483000b27ca2c805a8e4c8da016af932368002be4c8b2524a0000e08002800050e000a39322c8002bdf28b2
noncomputable def c2343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748627541) c2343trl c2343trr
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77538837) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x127c9ef900727c9e393e4f7bdef7c9839300018000), (unpackWindows 6 3 5 0x5a80aa2a92a4940028000), c2343t⟩
theorem c2343tll_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tll.values = true := by
  decide +kernel
theorem c2343tlr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tlr.values = true := by
  decide +kernel
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23834064840) c2343tll c2343tlr (by decide +kernel) c2343tll_closed c2343tlr_closed
theorem c2343trl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343trl.values = true := by
  decide +kernel
theorem c2343trr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343trr.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748627541) c2343trl c2343trr (by decide +kernel) c2343trl_closed c2343trr_closed
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77538837) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 782629217
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38ccdf337c3203c70f100c3c3030c4c0d
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf0e303830ecc3bf0e
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 2062637217
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f1c3c0c3100c3c3003c00f1
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30f333bccef337c32303b033
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 3342637217
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ec0cf30ff3370f13334c3100c3c3003c7c32
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 5902637217
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038ccdf337c3203c70f100c3c3030c4c0d
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00fc0cc0f3c3cf00f
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 9742637217
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac72c7bdf2005cbdef7c8017237bdf22b1c8def7c80172c7bdf22b1c806f7c80173263df22b1c80037c8000000006012538000180017201bdf22b1cc98f7c8
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16af932364b58806f96501543932c94002be4cb55016a39323640003e4c2810000cb30a04aa4800028101723931f6005cbe4c7d80000000ca05492800391d
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962652854216) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d6237cb2c8002b1f2cb2000a0001438b588072cb2000a37cb2c8002bdef9652d62f7be594002b1ef965000a37be594b588def9652d62c7be5954928000382
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a8df2647016af7c991c0003df26170001265985c002c996aab0154000120caa48072617000af7cb2c8b58bdf2cb2000b265b2c800031f2617
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779723156658) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748222821) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x24cb3df263e437c80393def63de37be4c7806f7c9839300018000), (unpackWindows 7 3 5 0x2d4b5880aa2a92a4940028000), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962652854216) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779723156658) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748222821) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 11022637217
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038f0cd3c0c8300e003c700f1000c3f030cc0c430f1
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f00ccf03330cc3cc033c3038cc0ef303bc033
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
