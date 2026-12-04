import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2250M : Machine 4 := unpackMachine4 20515985257
noncomputable def c2250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3300ff00ffc003f0000c030300c3c033f0
noncomputable def c2250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4c0fd00ff4c03d0ff3000c103f0400fd
noncomputable def c2250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2250tll c2250tlr
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff300fc00ff00ffc03fe0ff08003e0cf08cffd0c30803c203f080ffe
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2250t⟩
theorem c2250tll_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tll.values = true := by
  decide +kernel
theorem c2250tlr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tlr.values = true := by
  decide +kernel
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2250tll c2250tlr (by decide +kernel) c2250tll_closed c2250tlr_closed
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 20515985277
noncomputable def c2251tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c8e000e4d00438daf934000001b5ea000035ed7a8010e000e4d0f23806d7a0010ed7b5e80f238000180000000006000438000180010e01b5e80f23b5ed7a0
noncomputable def c2251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x91e436be2740023daf89d91e4000e2740020daf89d21e436be2740003daf2010008000e2740000003201010ef6be4d0f23bdaf934000036bc804879000389d
noncomputable def c2251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1040335960372) c2251tll c2251tlr
noncomputable def c2251trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x21e4d7b4efa47935ed3be21e401b4efa479006d3be0008d7b4ef800000715120000d7c5448879000038e91e4f6be274002000038e91e40000e38002006d3be
noncomputable def c2251trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x91d0f6bdb1c0053daf6c791d036bdb1c0050daf6c721d0f6bdb1e47400036c70014000db1cf23b5f144a3c8e01c5128043b5f144a21d0000db1c8740daf6c7
noncomputable def c2251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119857226) c2251trl c2251trr
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582301186205) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed78daf6bda01b40018000), (unpackWindows 6 3 5 0x247910f23c8e021c0020000), c2251t⟩
theorem c2251tll_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tll.values = true := by
  decide +kernel
theorem c2251tlr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tlr.values = true := by
  decide +kernel
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1040335960372) c2251tll c2251tlr (by decide +kernel) c2251tll_closed c2251tlr_closed
theorem c2251trl_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251trl.values = true := by
  decide +kernel
theorem c2251trr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251trr.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119857226) c2251trl c2251trr (by decide +kernel) c2251trl_closed c2251trr_closed
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582301186205) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 20515985297
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003f43fcc0c33033cc0030433f003fc030f0000c0303000fc03ff0
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff003fcc0ff30ffc03fe03ff80fc203ff403c2000f8c03f
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 20515985477
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f7f0fc003040fc100fc030fc000c03030fc0c0f0fc
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33fe3cffbf3fe3c0fbf03efc3f403c2000f803fe
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 20515985497
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fc00ff00f08003e00ff800c103f0403f0000c030300c3f000fd
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 24739985217
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff00f83fd0f0833e0304cf03fc033000c0c303cc00fd
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 36305217
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf833e03f43fd0f08cf03fc033000c0c303cc00c1
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 100785237
noncomputable def c2257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff070fc133f04c0c10030700c103f0430cc30fc0c00c00fc00030c00c03030c0fc330cc
noncomputable def c2257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0333c0c3f0303c0f03fe30ffb0f03c00f8c3c2000f803c2003f700fdc0f0803fe
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2257t⟩
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tl.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tr.values = true := by
  decide +kernel
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 100785437
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3c3c33f3cfc03c03f000c0c30f0c0c3c
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c0fe0ff8ffef3f43c20f040fd33f403e
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 100785477
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f7f0fc003040fc100fc030fc000c03030fc0c0f0fc
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c33fe3cffbf3fe3c0fbf03efc3f403c2000f803fe
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 164785257
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f4000230f0403c1c0f0400fd00307000130004300c000c030300000700c1
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf030fc0c0f03c000cc003c3c0c00fec03f8c3c200f0b03c2000f80003
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 164785277
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30002c03f4000230f0403c1c0f0400fd00307000130004300c000c030300000700c1
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c0c3f0303c0cc0030c00f0f030000c00fec03f8c3c200f0b03c2000fb0003
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 164785297
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fd00008c3c100f0703c1003f7000100304300c000c030300000700c1
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0c3f033000c0f03c3c0f00fe0000c003ec0f08c3c2003fb0003
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 164785437
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc30f3c3c00c0c30f0c0cfc
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe0f0803e03f4cfdf3f40fe
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 164785457
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x2003f700fdc0f0700c100f07c3c13c0070001f0004303c000c030300000400c1
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff03c3c0fcf033c00f0003f000c0f03c03f8003e003fb03c2f000803c2f0f080003
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 164785497
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f40002f0f0403c1c0f0400fd003070001f0004303c000c030300000700c1
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0cff0303c0fc0033c00f0f030000c00fec03fbc3c200f0b03c2000fb0003
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 2852785217
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203f43fd00080c100c0c30000403d
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c300f80030c0c3c3
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 4132785217
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000f80f0300f0c00fd000c030300030403c2
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 7972785217
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3fc00c103f4f3000c0c300cc0cf0
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c300f833e0c0c3c3
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 420785217
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83030ff43c200f8ff00304f3000c0c3033c00fd
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 804785257
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfdc000bf0010030433c1300073001000c03030cc030f001
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf30333c0cff033303f8c033f000803c2000f83033
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 804785277
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0020030433c1003f4f001000c03030cc033f001
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccf033fc0cc303300f08003e303fb3033
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 804785297
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000800c10cf0400fdcc004f001000c03030cc033f001
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33cc0ccf033fc0ccc03300f08003e303f83033
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 804785337
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe03ccc00fd00f08003ecc03000c1000c030303003033c1
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 804785437
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0400fdfc3f330fc3c3f000c1fc0f3303c3c0f0f030000c03030fc0c030fc
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03ccf33fe30ff833fe3cff8003e303fbf0fdcc3f4f0fd00f0803fe
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 804785457
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf333c0cff033000fbc00200f08c0fe0cf07f00100307303c000c030303c00400fd
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 804785497
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cc0f33303f803c2000f8f033003f400c10cf07303c000c03030fc007c002
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 804785537
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffccfff330fc30ff333fc0ffc3303c000c030300cfc0c0fc
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffe03ccc003e303f8c3fe03ff403c20cf043fc1003f40fc2
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 804785577
noncomputable def c2278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03c2000f8c0fe0030433c1000c03030cc0f000fd
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2278t⟩
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278t.values = true := by
  decide +kernel
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 8548785217
noncomputable def c2279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0cf83333f08cc20f0803e03f4ff00304f3000c0c3033c03fd
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2279t⟩
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  decide +kernel
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 22628785217
noncomputable def c2280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0cf83333f08cc20f0803e03f4ff00304f3000c0c3033c03fd
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2280t⟩
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  decide +kernel
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 3492785217
noncomputable def c2281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f7c0c1f00f700c1000c0303000304c0c1
noncomputable def c2281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fbc3c2000fb03c23c30bf0c200f08c3c2
noncomputable def c2281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2281tll c2281tlr
noncomputable def c2281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccff33ffccc3f33c3ccccf33f3ccf3f33
noncomputable def c2281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ff30f3c33f330f3cfcff3f30cc3cf30f
noncomputable def c2281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c2281trl c2281trr
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2281t⟩
theorem c2281tll_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tll.values = true := by
  decide +kernel
theorem c2281tlr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tlr.values = true := by
  decide +kernel
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2281tll c2281tlr (by decide +kernel) c2281tll_closed c2281tlr_closed
theorem c2281trl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trl.values = true := by
  decide +kernel
theorem c2281trr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trr.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c2281trl c2281trr (by decide +kernel) c2281trl_closed c2281trr_closed
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 4772785217
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf08003e30f0bc3c23cf0800fdf03f73030000c030300030403c2
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0fc3cff0fffc3c33f33cfccff3303ccc3f33ffccff3f3
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 1060785237
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc8056c58003964b316000e5908bd0079ac05b2c3cc34f2ccb0f30d3c65b401e6b008b6660fb2c62e400010300458f30d1c9316000060000000001805c90000060004580001800001981c601966660fb2c
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb3163cc1f2c0000f303835b163cc1f2c8b600795d6000001e60498b90079832659801e5759726000058eb32c3cd59a4002000058e01163cd59a58b900036210008000f2b57260003cad5b2c3cd59a4002660758e
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68039169) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e61981c0018000), (unpackWindows 11 3 5 0x166596cb31726598b9308b6598b5b16022c0020000), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68039169) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 1060785257
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0xd89c6465cf85b503627193e16e16d40d89c6400065cf280000043e151378d0000011b8544de340000005254170c00d89c64000000a0c0000000000000c000004340000003000000000e15090c0000043400e152224
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x11e85b8549534010d88f85495c410043626e1525710400047973e15254d000000854243100400000254170c40100010d8549508972271928000000401000000000003100400001000000e135
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 975528890690198352) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x43623e16e151c800001149505cd0e0000000000e15048010d8865cf854727192840000001808000010000000d0e10d89c0065cf859443627173e16e16510d89c85b85b8594000010385424d0e
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x10d85b8544e2e2719280000197130000008549505c4c00043573e15138b10d89c5cf854665843627216e1519960000043e152541e8000011b8549507a10d89c000003661800000000e150903
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4741762102350962) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4741643898477649) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x6e15253e15256e16e13e16e11973e10000e185b85b5cf85b52541700019785b8545cf8540038548549500065cf0e1509000006000003000000), (unpackWindows 7 4 6 0x436210d89c36271900010d89c64a000004000000), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 3) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 3) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 3) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 975528890690198352) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 3) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 3) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 3) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4741762102350962) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 3) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4741643898477649) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 1060785277
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0400fd003300ccc003043ff00c0300cf0000c030300cfc03f0c
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f33003f80cfe0c0cccfc2000f8c3c23000803c203f080f3e
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 1060785297
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f43f0c0030403c1033c03ff0000c030300c3c0300c
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc03303cccc3f3000f800fe03ff403c203f080cfe
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 1060785437
noncomputable def c2287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c2287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfcf3f0f3cffc0c3cf0f3f3c
noncomputable def c2287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c2287tll c2287tlr
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccffefff80fe00f833e0ffbffd0ff4ffd33f40c10f040fdf3f43c2
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tll_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tll.values = true := by
  decide +kernel
theorem c2287tlr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tlr.values = true := by
  decide +kernel
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c2287tll c2287tlr (by decide +kernel) c2287tll_closed c2287tlr_closed
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 1060785457
noncomputable def c2288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f03cfc0f0303c000c03030033c3303c
noncomputable def c2288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf07f00100307f0fc0c3f330fc3c3f0f001
noncomputable def c2288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212796) c2288tll c2288tlr
noncomputable def c2288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f8003e003fbc0023c0f7f03d003f403c2
noncomputable def c2288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccf033fc0cc0cfecc3f8f0fefc3fbccfe
noncomputable def c2288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2288trl c2288trr
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c2288t⟩
theorem c2288tll_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tll.values = true := by
  decide +kernel
theorem c2288tlr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tlr.values = true := by
  decide +kernel
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212796) c2288tll c2288tlr (by decide +kernel) c2288tll_closed c2288tlr_closed
theorem c2288trl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288trl.values = true := by
  decide +kernel
theorem c2288trr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288trr.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2288trl c2288trr (by decide +kernel) c2288trl_closed c2288trr_closed
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 1124785217
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83330ff43c200f8ff00304f3000c0c3033c00fd
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 1317105297
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb00f3fc83f2cfcbff203f40c1c304ccc00c0c30f3330fd
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 2597105297
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff200fb3f200c83f23fc80fd03070c1f33003030c0ccc00070fd
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 3877105297
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc803ecfc80320fc8ff203f40c1c304ccc00c0c30f3330fd
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 7717105297
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f200f80c100c0c3033300fd
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 8997105297
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010307ccc00c0c303330c01
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff200fb3f2c3f70320fc8ff2
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 10277105297
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb00f30c83f200f80c103f7c3000c0c303330cfd
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 14117105297
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03f3fc83f2cfcbff203f40c1c304ccc00c0c30f3330fd
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 15397105297
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff200fb3f2c0c83f23fc80fd03070c1f33003030c0ccc30070fd
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 16677105297
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd3333ccc00c0c30f0c00c1
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe3ffbffeffc803e0fcb3f23fc83fe
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 20517105297
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff00f83fd0fcb03f0304ccc3f30cf000c0c303fc00fd
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 21797105297
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307ccc00c0c3033300c1
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc03ec0f8ff2c3f43f2cfcbff2
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 1317105497
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13304cfc00c303030c3cfc
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c03ec0f8ff2c3f43f2cfcbff2
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 2597105497
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff200fb3f200c83f23fc80fd03070c1f3f003030c0cfcc0070fd
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 3877105497
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc803ecfcb0320fc8ff203f40c1c304cfc00c0c30f3f30fd
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 10277105497
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffbc0f0fc803e30f80c103f7c3000c0c3033f0cfd
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 14117105497
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffe00fbcfd0fc83fe03f7cfc0307c3000c0c3033f0cfd
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 15397105497
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff200fb3f2c0c83f23fc80fd03070c1f3f003030c0cfcf0070fd
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 16677105497
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcffefff803ef0c83f20ff8cfd03040fd33f003030c3c30f3f3cfd
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 20517105497
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f200f80c100c0c3033f00fd
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 21797105497
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f200f83fe03040fd00c0c3033f0cfd
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 1317265297
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3300c100c0c3033330c1
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefff803ecfc8ff2ffc83fe
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 2597265297
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f40013004ccc00c0c30f3300c1
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec03c3fecff8ffe3fcbff2c0c83f2cfc803e
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 3877265297
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fdf330c0100c0c3033300c1
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec03c3fecff8ffe3fcbff2c0c83f2cfc803e
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 7717265297
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f200f83fe03040fd00c0c303330cfd
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 8997265297
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40c1c3040fdf330c0100c0c303333c01
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec03c3fecff8ffe3fcbff2c0c83f2cfc803e
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 10277265297
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f4c01f004ccc00c0c30f3300c1
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00f0ffb3fe3ff8ff2ffc83f230cbc32cfc803e
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 14117265297
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3300c100c0c3033330c1
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcff8ffefff803ecfc8ff2ffc83fe
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 15397265297
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fdf330c0100c0c3033300c1
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe3ffbffeffc803e0fcb3f23fc83fe
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 16677265297
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f4c01f004ccc00c0c30f3300c1
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0fc3fecff8ffe3fcbff230c83f2cfc803e
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 20517265297
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4fcc0304ff000c0c3033c0ccc
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc03e0ff4ffd0fc83fe
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 21797265297
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f4cc1f3040fdf3300c100c0c3033330c1
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0fc3fecff8ffeffc803e0fcb3f23fcb03e
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 1317265497
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd3307cc103f7cfc0304c3000c303033f30c1
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef03c3fecff8ffeffc803e0fcb3f23fcb03e
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 2597265497
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f70013004cfc00c0c30f3f00c1
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef03c3fecff8ffe3fcbff2c0c83f2cfc803e
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 3877265497
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fdf3f0c0100c0c3033f00c1
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3fe3ffbffeffc803e0fcb3f23fc83fe
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 10277265497
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffbc0f0fc803e30f80c103f7c3000c0c3033f0cfd
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 14117265497
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffe00fbcfd0fc83fe03f7cfc0307c3000c0c3033f0cfd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 15397265497
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40c1c3040fdf3f0c0100c0c3033f3c01
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0fc3fecff8ffe3fcbff2c0c83f2cfc803e
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 16677265497
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f4c01f004cfc00c0c30f3f00c1
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0fc3fecff8ffe3fcbff2f0c83f2cfc803e
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 20517265497
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f200f83fe03040fd00c0c3033f0cfd
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 21797265497
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f200f83fe03040fd00c0c3033f0cfd
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 101425297
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfeffcb3f23fc803ec3f70c103f7c0c00c0c3003043f2
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 165425297
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f400100c0c30f0300c1
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f8cfef3f8ff2f0c83f2cfcbff2
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 229425297
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fd00c80c100c0c30f0330c1
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3fbff20fcb3f23fc803e
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 293425297
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcfe000c03e3fcbff233f83f203f70fd030403030c3c0cc3073f2
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 485425297
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0c103f70fd3007c0100c0c30f0300c1
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f8cfef3f8ff2f0c83f2cfcbff2
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 549425297
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec00fc320fc803e03040fd00c0c30f030c32
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 741425297
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfeffcb3f23fc803ec3f70c103f7c0c00c0c3003043f2
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 805425297
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f4c0100c0c30f0300c1
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f8cfef3f8ff2f0c83f2cfcbff2
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 869425297
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80fdc3f40c100c0c30f0330c1
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbff20fcb3f23fc803e
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 933425297
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40c100c0c30f0330c1
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cccfe3fcbff200fbcfe
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 1125425297
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c30f0330c1
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f803ecfc8ff2ffcb03e
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 101425497
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307c3c00c303030c00c1
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0f8cfef3fbff20fcb3f23fc803e
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 165425497
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f700100c0c30f0f00c1
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f8cfef3f8ff2f0c83f2cfcbff2
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 229425497
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fdc0c80c100c0c30f0f30c1
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbff20fcb3f23fc803e
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 293425497
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40c100c0c30f0f30c1
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ccfe3fcbff200fbcfe
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 421425497
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3f200f8cfef0f00c100c0c3030f00fd
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 485425497
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0303f83f200f8cfef0f40c130f4c3c00c0c30f0f00fd
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 805425497
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c30f0f00c1
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f8cfef3f8ff2f0c83f2cfcbff2
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 869425497
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f200f8cfe03040fd00c0c30f0f3c32
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 933425497
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330fc803e33f80c100c0c30f0f00fd
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 1189425497
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03e33fbcfe03040fd00c0c30f0f03f2
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 2661585217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4032f30703d03f40c1c304c3000c3030c004cc1
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f03e300fc0f3fcbff2f3c83f2cfc803e
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 2725585217
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80fdc3f403203070c100c0c30c00703d
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc0f333fff20fcb3f23fc803e
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 2789585217
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f403203070c100c0c30c00703d
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03f03cccf3fcbff2f3c83f2cfc803e
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 2853585217
noncomputable def c2354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c80fdc3f403203070c100c0c30c00703d
noncomputable def c2354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03f03cccf00f8003cfc8ff2ffcb003
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2354t⟩
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354tl.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354tr.values = true := by
  decide +kernel
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 3045585217
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203f70fd00cb0c100f700100c0c30030703d
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0f3fcbff2f3c83f2cfc803e
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 3109585217
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80fdc3f403203070c100c0c30c00703d
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03f03cccfffc803e0fcb3f23fcb03e
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 3173585217
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3233cb03d03f70fdc0040c100c0c3000070c1
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00fc03fc0fffc803e0fcb3f23fc8c03
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 3365585217
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb03d03f70fdf0040c100c0c30c0070c1
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccf3fcbff2f3c83f2cfc803e
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 3429585217
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c80fdc3f403203070c100c0c30c00703d
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccfffc803e0fcb3f23fc8c33
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 3493585217
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80fdc3f403203070c100c0c30c00703d
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccfffc803e0fcb3f23fc8c33
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 3685585217
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80fdc3f403203070c100c0c30c00703d
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333fff20fcb3f23fc803e
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 3813585217
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c803203f70fd03cb0c100f700100c0c30030703d
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33c03e30ccff20fcb3f2ffc8c0f
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 3877585217
noncomputable def c2363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00f8ff2ffcb03e0fc80fdc3f40c100c0c30c3073f2
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  decide +kernel
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 5221585217
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00f8ff2ffc80030fc80fdc3f40c100c0c30c3073f2
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 5285585217
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f700100c0c3000040c1
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333c03ecfc8ff2ffc8003
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 5349585217
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4032c0cb0c100c0c3003040fd
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0033fcbff200f8c03
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 5541585217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c303030c30c1
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333c03ecfc8ff2ffcb03e
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 5605585217
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf200cb03203f403dc0f70fd0304c01f00400100c0c30c0070c1
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03f003300cc0f00f8ff2ffc83f233cbcf2cfc8003
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 5669585217
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4032c0cb0c100c0c3003040fd
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333f03e3fcbff200f8003
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 5861585217
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00f8ff2ffc80330fc80fdc3f40c100c0c30c3073f2
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 5925585217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c3030040c1
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cf00f333c03ecfc8ff2ffc8033
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 5989585217
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4c32f0cb0c100c0c3003040fd
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0333fcbff200fbc33
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 6245585217
noncomputable def c2373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00f8ff2ffc80330fc80fdc3f40c100c0c30c3073f2
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2373t⟩
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  decide +kernel
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 7717585257
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f200f80c100c0c300c300fd
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 7717585457
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1ccf0f3c00c0c300cf3f3c
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00fb03e333cff2c3f43f2cfcbff2
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 11621585217
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333c33e0fc803e000c0fd3fc00c13cc003030c033033c03fd
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 11685585217
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc100c07030130c070001000c0303000004c001
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb00f200fcb0032003f700fd000c800f2
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3300c0c03c300cc003000f80003c000c3003
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cc30f0c33c030f0003f000f0c03f030f
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 11749585217
noncomputable def c2378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11be000058e000001d5e4b1be000038241d00000e0b8740000382000800016380020003aad46f8000eab77c580001800000000060004580001800000000c8071be0003aad
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdf0e000100c0000e12403063601d6fcb78d8075bf23a0e000100d1bc0e12dcac6f0384b7280040070dca46f0003372b1bc000cdca0030384b72808d8075bf2
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3418257112514) c2378tll c2378tlr
noncomputable def c2378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63601c257f78d807095f46ee000e15f1bb8003857023601c257c18d8070e4bde3601c392c000007093f0001094b08f78d8000e330236000f90c0078003857
noncomputable def c2378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x636064b1cf78d8192c7346f0384a5bf1bc0e1296f0236064b1cf1be000c96f0010384a5bf78dc252c630237094b18c18dc252c6346f800325bc00c0e1296f
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69545059) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3834734708239) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe1200e000300018000), (unpackWindows 15 3 5 0x18df11be6f1b0636046f1bc23780031c3a10740008df0e741c0020000), c2378t⟩
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tll.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlr.values = true := by
  decide +kernel
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3418257112514) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trl.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trr.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69545059) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3834734708239) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 11941585217
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0cf83f200f800303f4ff00304f3000c0c3033c03fd
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 12325585217
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800fdf00c8c0f2fc0043301000c030303c00400c1
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33fc00fcc03c030ffc0cc0c330c0cf30333c0ccc00f
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 12645585217
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0cf83f200f803303f4ff00304f3000c0c3033c03fd
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 15397585237
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4cc1f307c3df0300c100c303030c30c1
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccfef3f8cffffc803e0fcb3f23fcb03e
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 15397585337
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8cff03f43f200fbc0c030400c00c0c303033c3d
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 15397585377
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd0307c3d3f30cccf333fccffc3cf03fc3c3000c0c3033c3c0c
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff8f3e33f8ffe30f83f200f8ffdf3f43fdfff433e
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
