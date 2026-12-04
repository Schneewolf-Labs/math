import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2035M : Machine 4 := unpackMachine4 5909583217
noncomputable def c2035tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3281ffdd0000b8dc03b9490000028174209000002813fdd0000b8dc0000000000018000000c6fb2180000ee000b8da887dd0000b8dc0
noncomputable def c2035tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1fee0171bec1fba10001b7ea9000eec6db7ea9000070171beb987fee001b7ea9fb9550000069584155000006953ffee001b7ea9fffee001b7ea9
noncomputable def c2035tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3747885697) c2035tlll c2035tllr
noncomputable def c2035tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xec86538201dca2e36dbd53b9550171b6f50000000065382ffdca0000dbd53ffee0171bec187fee0171bec1fffee0171bec17420a0000dbd5
noncomputable def c2035tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7db6fdfba87fff036fdfbafffff036fdfba743ff036fdfba01dca00005c26fba1000005c2601fff036fdfba3ffff036fdfba
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 775411998) c2035tlrl c2035tlrr
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2045014342483649) c2035tll c2035tlr
noncomputable def c2035trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffdd0036fdfc2fffff2e37dfba3fdd0036fdfc287dd0036fdfc23ffff2e37dfbafba1f2e37dfba01fff2e37dfba743ff2e37dfba87fff2e37dfba
noncomputable def c2035trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1dca2e37dacb87dd000000837ffdd0000008373fdd00171b8370000700003717fba1000000483000ee0000050f000eec6fb250f00007df643717
noncomputable def c2035trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32753420600451) c2035trll c2035trlr
noncomputable def c2035trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xfba1f001b777787fee000b856ffffee000b856ffba10000b856f7420a00005ae3fffee0000d85f01fee2e36d85fffdca00005ae33ffee000b856f
noncomputable def c2035trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfffff0171b7773ffff0171b77787fff0171b77701fff0171b77787fff001b7777fffff001b7777000ffc6db7777743ff0171b777
noncomputable def c2035trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1125895613675383) c2035trrl c2035trrr
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2045014318307423) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1095992074170) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x2e37d0171b000b8c6db7001b7c6fb22e36d0000d00005df6430000300000), (unpackWindows 22 4 5 0xfffff87fff3ffff743ff01ffffba1f000fffba10ffdd087dd03fdd0fffee87fee3ffee743ee01fee000ee7420affdca01dca0000700000), c2035t⟩
theorem c2035tlll_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlll.values = true := by
  decide +kernel
theorem c2035tllr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tllr.values = true := by
  decide +kernel
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3747885697) c2035tlll c2035tllr (by decide +kernel) c2035tlll_closed c2035tllr_closed
theorem c2035tlrl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlrl.values = true := by
  decide +kernel
theorem c2035tlrr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlrr.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 775411998) c2035tlrl c2035tlrr (by decide +kernel) c2035tlrl_closed c2035tlrr_closed
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2045014342483649) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trll_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trll.values = true := by
  decide +kernel
theorem c2035trlr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trlr.values = true := by
  decide +kernel
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32753420600451) c2035trll c2035trlr (by decide +kernel) c2035trll_closed c2035trlr_closed
theorem c2035trrl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trrl.values = true := by
  decide +kernel
theorem c2035trrr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trrr.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1125895613675383) c2035trrl c2035trrr (by decide +kernel) c2035trrl_closed c2035trrr_closed
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2045014318307423) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1095992074170) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 5909591217
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca996976e572a6da5db940006603281000e5a5f2e4003b697cb901dd76d2ea1ca48000281000000006000005f3018001dc02d2ea00000003281
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b954be670c0775f3050f000e000dc5c003e6037173b954bb6938ee5000048300010194e0800052f981e3b940016898077000050f
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14be5b4b9697bb6802d2f9852ed000b980c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 5909599217
noncomputable def c2037tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x7016dbeb901dca016dbee1fb95500000695000000000328100000df643281c4155000006953b94900000281fb958000b6dc0c4158000b6dc0000ee000b6da8000000000018000000b6fb21803b958000b6dc05620900000281
noncomputable def c2037tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xfbbee2db7dfaac43ee2db7dfaa000ee2db7dfaa72b1000005b2682b1000005b263bbee2db7dfaa00000ec865382000002db7d91e3b955016db6f587dca016dbee15620a016dbee1000000006538201dca00005b26
noncomputable def c2037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2108631397809889) c2037tll c2037tlr
noncomputable def c2037trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1dca2db7dacb77dca0000dc57c41580000083700007df643717fb958000008373b958016db837000ee0000050f000eeb6fb250f72b100000048382b102db7dfaa01dca0000048382b10000004830000700003717
noncomputable def c2037trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x87ddf016db7775621f016db77701ddf016db777c43ee000b656f72b10000b656f77ddf016db7775620a00005adb3bbee000b656f77dca00005adb5620a0000dc5701dca2db6dc5787dca00005adbfbbee000b656f
noncomputable def c2037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2390106350607447) c2037trl c2037trr
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2017673323470762) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2db7d016db000b6b6fb200005df6430000300000), (unpackWindows 19 4 5 0x5621f87ddf77ddf01ddfc4158fb9583b95882b1072b10c43eefbbee3bbee000ee5620a87dca77dca01dca0000700000), c2037t⟩
theorem c2037tll_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tll.values = true := by
  decide +kernel
theorem c2037tlr_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tlr.values = true := by
  decide +kernel
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2108631397809889) c2037tll c2037tlr (by decide +kernel) c2037tll_closed c2037tlr_closed
theorem c2037trl_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037trl.values = true := by
  decide +kernel
theorem c2037trr_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037trr.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2390106350607447) c2037trl c2037trr (by decide +kernel) c2037trl_closed c2037trr_closed
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2017673323470762) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 5915855217
noncomputable def c2038tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3eee01c6b8407bc6b8ac901ef5ae2b2407be2b8ac90000000ca05dbb800061500000000603776000018072920000a05dbb80038b1
noncomputable def c2038tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56b891e00018948e08000571238200015c4a47807bd715ae101ef1ad6b8407bd6b5ae101ef8ad6b840000065382
noncomputable def c2038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33166678753) c2038tll c2038tlr
noncomputable def c2038trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dc38e25b8003d6b5c5e000f8ad7178003d715c5e3bb601c717807d8e35c5e3b94001709807700b8daa000f1c4b6e8003c6b5c5e
noncomputable def c2038trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeed8005be3000f1ae2f2c003d6b8bcb000f8ae2f2c003d712bcb3b94000120c077000050f000e000dc5c07d8e38bcb
noncomputable def c2038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013680494) c2038trl c2038trr
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103516446) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x315c56b88d7038e2b8ae2b5ad6b1ad471ad71200e200140018000), (unpackWindows 7 3 5 0x776c07dbb7701dc77280038000), c2038t⟩
theorem c2038tll_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tll.values = true := by
  decide +kernel
theorem c2038tlr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tlr.values = true := by
  decide +kernel
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33166678753) c2038tll c2038tlr (by decide +kernel) c2038tll_closed c2038tlr_closed
theorem c2038trl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038trl.values = true := by
  decide +kernel
theorem c2038trr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038trr.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013680494) c2038trl c2038trr (by decide +kernel) c2038trl_closed c2038trr_closed
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103516446) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 5925447237
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f203c70f133c4cccf33300c00c30303030c31
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffff8033c03c3fecff80fe3fcbff2c3f8ffe
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 5925447257
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f230c40f100c0c0cc0c70f1
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333c033ffc80fec3fb033
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 5925447277
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f1c0c83f230c7c3100c0c0cf0300f1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf33fbcfeffc80fec3f8033
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 5925447297
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c03303fb0fec0ccff20fcb3f203c40303030c31c3c7ff2
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 5925447337
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24a780006c10000000ca0400042c3281002b0b6e1d0f250010b643c956dc2d924a4800028192b30b6e0d00796e16da892b200020d24ac8000814000000006000006e1618001e4085b6a00005b70b54
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf255b707db000f0b0e45cf2500107db01e5b85943c079000050f01e4085943c00380039173c956db72f8f250005ca63c9400372f80005865382000f0b6fb24000006538200016df6a78f250000483
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2518934206145) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x85b7b85810b5b7000210b0c0018000), (unpackWindows 4 3 5 0x1e479280038000), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2518934206145) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 5925447397
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c03303fb0fe003cff20fcb3f203c40303030c31c3c7ff2
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 5925447457
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8c3100c0c3cf0f3c31
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfeffc80fec3fbcfe
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 5925447477
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f1f0c83f230c7c3100c0c3cf0f00f1
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf33fbcfeffc80fec3f8033
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 5925447497
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0c3cf0f00f1
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fcfe03fb0fe33f8033
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 5925447537
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1303eb97ec3c149000002816298c0000fadc000007d72facc01e0a0000fadc8298c0000fadc3c14c001f5cb0000f0001f5ca86314c001f5cb03c15700000794000000000018000000ae5f51805319700000794ec14c001f5cb0
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6298c00005ba68298c00005ba6000007d73b99e0000000065382000007d46538201e0a00005ba66760a03eb9db18760a03eb9db15318a03eb9db1000000000328100000cbea328101e0a03eb9db10000703eb9dc1
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1461839363834497) c2048tll c2048tlr
noncomputable def c2048trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7cbea38176314c0000063f000f0ae5f550f8298c00000483000f00000050f0000700003817ec3b07d73beaa01e0a00000483633b07d73beaa8298c7d73beaa000f07d73beaa3c3b07d73beaa6298c00000483
noncomputable def c2048trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6761d03eb986f8761d03eb986f5319d03eb986f3c3b0001f5567ec3b0001f556701e1d03eb986f01e0a7d72f6578298c001f55676760a0000f6573c14c03eb963f5318a0000f6578760a0000f657633b0001f5567
noncomputable def c2048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4153181835626047) c2048trl c2048trr
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1734533237161642) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x3eb9ae5f5001f57d72f0000fcbea30000300000), (unpackWindows 19 4 5 0x8761d6761d01e1d5319dec3b03c3b0633b0000f08298c6298cec14c3c14c6314c8760a6760a01e0a5318a0000700000), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1461839363834497) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048trl_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048trl.values = true := by
  decide +kernel
theorem c2048trr_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048trr.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4153181835626047) c2048trl c2048trr (by decide +kernel) c2048trl_closed c2048trr_closed
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1734533237161642) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 5925447577
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc3fbff203f8033cfcb0f10fc8c3100c0c3c03c4ff2
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 5925447597
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0c3c30c70f1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00fc3f8033003c0cf
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 5931847217
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff203c70f100c0c31f0c7c32
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf33fbcfef0f80fec3f8033
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 5935047217
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f033c3f8033c03fff2cfc8ff2c3c403030c40f10fc80fe
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 5941447217
noncomputable def c2053tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xadde32813b14900000281541890000028100000000032813b150000b3ab083150000b3ab00000000000180000009d6ef180000ec000b3aa8cb150000b3ab0
noncomputable def c2053tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x62a0c2ceb7caa01d8a000059a662a0c000059a6000ec2ceb7caa000000006538200000bbc6538201d8a01675bc15418a01675bc16658a01675bc1000002ceb779e
noncomputable def c2053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30088321969) c2053tll c2053tlr
noncomputable def c2053trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7adde36178315000000617cb15000000617000070000361762a0c00000483000ec0000050f8332c2ceb7caacb32c2ceb7caa01d8a00000483000ec9d6ef50f
noncomputable def c2053trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x665990167565f3b1500167565f01d990167565f541990167565f3b32c000b35578332c000b35575418a0000584f6658a0000584f62a0c000b3557cb32c000b3557
noncomputable def c2053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32479296321599) c2053trl c2053trr
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1041427243695274) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2ceb701675000b39d6ef00005adde30000300000), (unpackWindows 16 4 5 0x665995419901d99cb150831503b150cb32c8332c3b32c62a0c000ec6658a5418a01d8a0000700000), c2053t⟩
theorem c2053tll_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tll.values = true := by
  decide +kernel
theorem c2053tlr_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tlr.values = true := by
  decide +kernel
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30088321969) c2053tll c2053tlr (by decide +kernel) c2053tll_closed c2053tlr_closed
theorem c2053trl_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053trl.values = true := by
  decide +kernel
theorem c2053trr_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053trr.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32479296321599) c2053trl c2053trr (by decide +kernel) c2053trl_closed c2053trr_closed
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041427243695274) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 5944647217
noncomputable def c2054tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc703f130fc700f1000c03031003c403f1
noncomputable def c2054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc8cff2f3fc80ff2c0fc8c3f2f0fcb0ff2
noncomputable def c2054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2054tll c2054tlr
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3f30cff033c30cf0cf3cc00fc00cf000fc03f8fff2fffc800fe000ccc0cf
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2054t⟩
theorem c2054tll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tll.values = true := by
  decide +kernel
theorem c2054tlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlr.values = true := by
  decide +kernel
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2054tll c2054tlr (by decide +kernel) c2054tll_closed c2054tlr_closed
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 5947847217
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00cc0fec3fb00f3fc83f2cfc80f100c0c31c3c7ff2
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 5954247217
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0cfff200cf00fcfcbc320fcb0f100c00f130c8ff2
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 6149447237
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbff10fcb3f1c3c43f13fc73ccc3303cc003003003c30f003300f1
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00f00cc00f3f3bff20f3b3ceff380cf
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 6149447277
noncomputable def c2058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3303cccf3000c00c00f0c3c00cc
noncomputable def c2058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcbff10fc73f13fc4032
noncomputable def c2058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2058tll c2058tlr
noncomputable def c2058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3803330cf3ce00380ce0f38fce
noncomputable def c2058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2058trl c2058trr
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2058t⟩
theorem c2058tll_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tll.values = true := by
  decide +kernel
theorem c2058tlr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tlr.values = true := by
  decide +kernel
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2058tll c2058tlr (by decide +kernel) c2058tll_closed c2058tlr_closed
theorem c2058trl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058trl.values = true := by
  decide +kernel
theorem c2058trr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058trr.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2058trl c2058trr (by decide +kernel) c2058trl_closed c2058trr_closed
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 6149447297
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f10f333cc033003003c30f0c3330f1
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cfce0f3b3ceff380cf
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 6149447337
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f103f3000f1033c4cff0000c00f30303c003cc
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03f300fc80fcec00cf0ff3
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 6149447377
noncomputable def c2061tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f10f333cc3f333f003330f000c00f00fc30cc
noncomputable def c2061tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8f32fcc83f2ffc43320fc73f13fc7332
noncomputable def c2061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2061tll c2061tlr
noncomputable def c2061trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccfceff38033fc383ce0c3b30e3c3b3ce
noncomputable def c2061trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfffcc00fc03cccf
noncomputable def c2061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2061trl c2061trr
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2061t⟩
theorem c2061tll_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tll.values = true := by
  decide +kernel
theorem c2061tlr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tlr.values = true := by
  decide +kernel
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2061tll c2061tlr (by decide +kernel) c2061tll_closed c2061tlr_closed
theorem c2061trl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trl.values = true := by
  decide +kernel
theorem c2061trr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trr.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2061trl c2061trr (by decide +kernel) c2061trl_closed c2061trr_closed
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 6149447397
noncomputable def c2062tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82ac04e76a55d80139da9ef6004e76a40780139da90000000ca040003aa32813f6004e76a7b05272dcd855940027360f05272dcd83c1400273600000000180000197546000780009ca8ec140027360009013976c
noncomputable def c2062tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82badcefb08003b73bec201fadcefb095dea73bec282ba9cefb08fdea73bec2ef7a9cefb08003a73bec200015194e08000273b91e000e04e7704fd865b9da9576196e76a7bd865b9da900000194e0807ea73bec2
noncomputable def c2062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32318922153) c2062tll c2062tlr
noncomputable def c2062trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9cbab2fb050139b3782ac04e5aefb050000b27000e000e05c003baa381755940002c9c078000050f82ac000120ecab0000483ec149cefb695deb73bec2ef7adcefb08f05273beda3c14000120c07865d550f
noncomputable def c2062trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bdee5b986f3f7b96e61bd5dee5b986fef7a04e61bcfde813986f577a04e61bc07ee5b986f01fa04e61bcfd8272d567ef609cb559fbd800095673f60002559d5d8000956782ac002559e0ae813986f
noncomputable def c2062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032175414103) c2062trl c2062trr
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090576957122) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b902739755397272d0012ea8c0018000), (unpackWindows 15 3 5 0x1def55de9fbd82ba03f60ab77b057607ec00782acaec1478280038000), c2062t⟩
theorem c2062tll_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tll.values = true := by
  decide +kernel
theorem c2062tlr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tlr.values = true := by
  decide +kernel
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32318922153) c2062tll c2062tlr (by decide +kernel) c2062tll_closed c2062tlr_closed
theorem c2062trl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trl.values = true := by
  decide +kernel
theorem c2062trr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trr.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032175414103) c2062trl c2062trr (by decide +kernel) c2062trl_closed c2062trr_closed
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090576957122) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 6149447477
noncomputable def c2063tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfcc3c303c00c303003c00fc
noncomputable def c2063tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ff1ffc4c32f3c43f103c70f133c73f1
noncomputable def c2063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2063tll c2063tlr
noncomputable def c2063trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ce3f3bfcef038cce3fcbff230383ce
noncomputable def c2063trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf003f00f033fccf
noncomputable def c2063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2063trl c2063trr
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2063t⟩
theorem c2063tll_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tll.values = true := by
  decide +kernel
theorem c2063tlr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tlr.values = true := by
  decide +kernel
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2063tll c2063tlr (by decide +kernel) c2063tll_closed c2063tlr_closed
theorem c2063trl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063trl.values = true := by
  decide +kernel
theorem c2063trr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063trr.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2063trl c2063trr (by decide +kernel) c2063trl_closed c2063trr_closed
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 6149447497
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c0fcec00ccc00f003c433f1000c0c0f000ff003f2
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 6149447537
noncomputable def c2065tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a60139da901e004e76a400901397ec0000000ca0400065f528153140027360f050009cd8000000006000780009ca800009cbeb23b050009cd8
noncomputable def c2065tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fa9cefb08f05273beb2ec149cefac8003a73bec200000194e080003ea5382576004e76a7bd80139da9000e04e7704000273b91e
noncomputable def c2065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088775495081) c2065tll c2065tlr
noncomputable def c2065trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14c50000b27ec140002c9c078000050f000e000e05c003e5f58173c14000120d8ab00004833f7a9cefb095dea73bec2ef7a9cefb0a0ab0000483
noncomputable def c2065trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e61be0ae813986f3f7a04e61bd5de813986f5760002559fbd8000956701e09cbd55e0a600095673f60002559c07e813986f
noncomputable def c2065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032135611967) c2065trl c2065trr
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245906382530) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9ce5f54e5e00240018000), (unpackWindows 15 3 5 0x1def55de9fbd82ba03f7bd82bb03f6003c20a6760a3c14a6280038000), c2065t⟩
theorem c2065tll_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tll.values = true := by
  decide +kernel
theorem c2065tlr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tlr.values = true := by
  decide +kernel
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088775495081) c2065tll c2065tlr (by decide +kernel) c2065tll_closed c2065tlr_closed
theorem c2065trl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trl.values = true := by
  decide +kernel
theorem c2065trr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trr.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032135611967) c2065trl c2065trr (by decide +kernel) c2065trl_closed c2065trr_closed
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245906382530) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 6149447557
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f10ff33fc03f003003c30f0c3f30f1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cfce0f3b3ceff380cf
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 6149447577
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f10ff33fc03f003003c30f0c3f30f1
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cfce0f3b3ceff380cf
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 6149447597
noncomputable def c2068tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15660139da901e004e76a400901397ec0000000ca040003ea3281b3140027360f050009cd80000000060000065f518001e000272a3b050009cd8
noncomputable def c2068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x156ea73bec23f7a9cefb0a0ab273beb2000e9cefb0807ea73bec200000194e080005465382b76004e76a7bd80139da9000e04e7704000273b91e
noncomputable def c2068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088775495081) c2068tll c2068tlr
noncomputable def c2068trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b050000b2782ac04e58fc0038003817000efa8e05ecc50000b2782ac000120c078000050fef7a9cefb08f05000048362ac000120c07865f550f
noncomputable def c2068trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e61bd56e813986f3f7a04e61bedde813986fb760002559fbd800095673c149cbed5d56600095673f60002559c07e813986f
noncomputable def c2068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41089739) c2068trl c2068trr
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3152144481986) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e72faa72f0012fa8c0018000), (unpackWindows 16 3 5 0xef7b6ef4fdeaadd01fb055bbd85bb03f6003c1566760a3c1566280038000), c2068t⟩
theorem c2068tll_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tll.values = true := by
  decide +kernel
theorem c2068tlr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tlr.values = true := by
  decide +kernel
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088775495081) c2068tll c2068tlr (by decide +kernel) c2068tll_closed c2068tlr_closed
theorem c2068trl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068trl.values = true := by
  decide +kernel
theorem c2068trr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068trr.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41089739) c2068trl c2068trr (by decide +kernel) c2068trl_closed c2068trr_closed
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3152144481986) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 6152695217
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd033c433f10ffc4cff0000c00f30303c000f1
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03f300fc80fcec00cf0ff3
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
