import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2159M : Machine 4 := unpackMachine4 2646567497
noncomputable def c2159tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33e4000df524f900037d433e4cab1f124f90eac7c4000ccab1f124f932ac7c4000c3ab1f100030003794000cc8b1f10cfb000079400000000602cf4000018093ec0001e50cf90eac7c4
noncomputable def c2159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c9ec8b2b24067b2acac97d9e000ea84000322c8990000cab2264067b22cac993d40000a064f932ac7d433d40000a064f90eac7d493e4c8b1f50cf90eac7d433e4cab1f500000003281
noncomputable def c2159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891526760404) c2159tll c2159tlr
noncomputable def c2159trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd16558f8cf9459563e33ec01d58f8cf9559163e93e556458fa4fb007563e7c9e0016ca80005591302019e0016ca80000065302019e3ab2365f278eac8d900011644c08003559163e
noncomputable def c2159trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19f56564cdf27d595933019f16564cc06780759337c9e01d64cdf27c595933019f56464cc067800050f7c9e000143e4f9559563e000d56558f8cf9559563e7d9e000100df27d591933
noncomputable def c2159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540814554686) c2159trl c2159trr
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140960115401) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55958b2a01d6ac8b2ac1d58c8b00018000), (unpackWindows 9 3 5 0x49f633ed27c8cf93ecf7c9e033c0030000), c2159t⟩
theorem c2159tll_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tll.values = true := by
  decide +kernel
theorem c2159tlr_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tlr.values = true := by
  decide +kernel
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891526760404) c2159tll c2159tlr (by decide +kernel) c2159tll_closed c2159tlr_closed
theorem c2159trl_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159trl.values = true := by
  decide +kernel
theorem c2159trr_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159trr.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540814554686) c2159trl c2159trr (by decide +kernel) c2159trl_closed c2159trr_closed
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140960115401) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 2659367497
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c0c40f1c3c70fc33f303c00c303003f3cfc
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3ffbffe300ffc20ffb3c2f3083c23f0b3fe
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 2665767497
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcf1c3c4cf1f00b0fcc0c703c00c303003f00f1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0fcff8ffefff8cfef3fbfc2cf08fc2f0f83fe
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 2688167497
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303f3c233083c23f0b03103c40fc00c303cc3f30f1
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 2752167497
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0fcf08cc20f08fc2c3c703103c40fc00c303cc3f3002
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 2816167497
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc00cc033f083c2cf08003c3c703103c40fc00c303cc3f0cc2
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 2944167497
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0fcf08cc20f08fc203c70fcc0c703c00c003c03f30f1
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 3008175497
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f3f08c030f0b00d330b3c2c3c703103c40fc00c303cc3f000d
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 3008191497
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cfc2300c3c20008cc2cf0800d03c70f1c3f0030c0f00fcc0c700d
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 3008199497
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103f30fc00c003cc0f0031
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3f08003300c3c2030b0c2330b3c2
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 3008215497
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f1333f0c0fc033f0c031300f03330cccc33030000c0303000cc000fc
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fcc00c33c2ccf08300fcc308cccd0c308c0cd3003400cd0333403c2
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 3008239497
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c3003cc00c03c20030830c20000c000d300c400f1003f00030000f0c03c000c4c00d
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 3008295497
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1300f4c03100ff00ffc003c43ff0300f033f0000c030f003fc000fc
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcfcc00c300f0c33c30c200f080ffd00ff4c3fd33ff40fc2
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 3008311497
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2300c3c2030b0c2330b3c2
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 3008319497
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33d300f4033d303c40331003c4ccf1333f0c0fc033f0033c000c0c03c003f0c031
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fcf30c0cc30f30c300f0c30f33c2cc00c03c2cc3080cc20cf0b30c3
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 3075367497
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc038c033f083c2cf0800ec3c703103c40fc00c303cc3f0cc2
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 3078567497
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40fc00c003cc0f30fc
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003b00e300f3c2c308cc20f08fc2
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 3081767497
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f00e300cfc20f0b3c2003800203c70f1c3f0030c0f00fcc0c4cc2
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 3084967497
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c70f1000b0fc00c303c03f3031
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003300c00e0f0b3c23f0b00e
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 3094567497
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3080f1c3c733130c43313cc403103f30fc0cf003000f303cccf3031
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f300c0cec338f030c3800ec03b3c233083c23f0b30e
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 3100967497
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00c300f0000c000e3003830030c30800f10000800fc000c0c03c300c403c2
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 3113767497
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330bcc23008cf1f3c7c0203c70fcc0c703c00c303003f30f1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f3ff83fecffbffe33fb03ef0fbfc2cf08fc200fbcfe
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 3116967497
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0f8c033f083c2cf0803ec3c703103c40fc00c303cc3f0cc2
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 3129767497
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e300cfc233083c2cf0803e
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 3136167497
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40fc00c003cc0f30fc
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300c00fc03f3c2c308cc20f08fc2
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 3264175497
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f3f08c330f08ccd330b3c203c70fcc0c703c00c3c3003f30f1
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 3264215497
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70fcfcf00fcc0c433cccf303c00c3c30f0f0f3c
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc0f30cfc3333cf3c23f0bcc2f334cc20f0bfc2
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 3264295497
noncomputable def c2186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc333f003fc330f0000c0f0300c3c033f0
noncomputable def c2186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c4c3fc300f000fc00ff00ffc
noncomputable def c2186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2186tll c2186tlr
noncomputable def c2186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3080ffd33ff403fd303f430fdcc3f4c3fd
noncomputable def c2186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3f30cf0cf3c300f00f080fc2cc0cc30cf
noncomputable def c2186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2186trl c2186trr
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2186t⟩
theorem c2186tll_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tll.values = true := by
  decide +kernel
theorem c2186tlr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tlr.values = true := by
  decide +kernel
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2186tll c2186tlr (by decide +kernel) c2186tll_closed c2186tlr_closed
theorem c2186trl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trl.values = true := by
  decide +kernel
theorem c2186trr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trr.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2186trl c2186trr (by decide +kernel) c2186trl_closed c2186trr_closed
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 3331367497
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f3338c33cf08cc20f08fc203c7031f0c40fc00c303cc3f30f1
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 3337767497
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c70fc00c303c03f3031
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccce30ccfc233083c2cf0b00e
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 3340967497
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7031f0c40f103f30fc00c003cc0f0031
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3338c33c03f3c2c308cc20f08fc2
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 3356967497
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c70fc00c303c03f3031
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc0f0c3ccce0f0b3c23f08c33
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 3363367497
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bc3103c70f103f30fc00c303cf0f3031
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff3f8c33f0cffc20f0b3c23f08cfe
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 3369767497
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023308cf103c70f1f3c70fcc0c703c00c303003f3c31
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303cffe0ffb3fefffbc3e33f8fc20f0b3c2ff0bcfe
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 3372967497
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2f0c40f1c3c70fc00c303c03f3031
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f8c33303ffc20f0b3c23f08cfe
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 3395367497
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0080f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303f3ce3f3bfce3f0bfc2f3083c2cf083ce
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 3401767497
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02330bcf1c3c4cf1000b0fcc0c703c00c303003f00f1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303cfce0f3b3ceff3800e0338fc20f0b3c2ff0b0ce
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 3411367497
noncomputable def c2196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3333c3ccf3f33c3c0f3f03c000c3c030300f0333c
noncomputable def c2196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1300c400f13c3c7ff3c0fcf33f3c3fcf000fc
noncomputable def c2196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c2196tll c2196tlr
noncomputable def c2196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3bf0ce0cf3b33ce00f0bf00efc00830c2cc308f0ce
noncomputable def c2196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fccfccf3f3fcfcff0f3cc0cff0333c3cc33f3
noncomputable def c2196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2196trl c2196trr
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2196t⟩
theorem c2196tll_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tll.values = true := by
  decide +kernel
theorem c2196tlr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tlr.values = true := by
  decide +kernel
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c2196tll c2196tlr (by decide +kernel) c2196tll_closed c2196tlr_closed
theorem c2196trl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trl.values = true := by
  decide +kernel
theorem c2196trr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trr.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2196trl c2196trr (by decide +kernel) c2196trl_closed c2196trr_closed
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 3427367497
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1f00b0f1c0c40f133c70fc33f303c00c303003f3cfc
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3ffbffe30cffc20ffb3c2f3083c23f0b3fe
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 3433767497
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcf1c3c4cf1f00b0fcc0c703c00c303003f00f1
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fcff8ffefff8cfef3fbfc2cf08fc2f0f83fe
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 3456167497
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33f0ccfc20f0b3c2ff08cc203c70f1c3f0030c0f00fcc0c7cc2
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 3584167497
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303f3c233083c23f0b03103c40fc00c303cc3f30f1
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 3648175497
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cfc230cc3c2c334cc2cf0b0f1c0c40f103f003000f303cc3f00cd
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 3648199497
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33703103c70f103f30fc00c003cc0f0031
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3f08c33003c3c2030b0c2330b3c2
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 3648215497
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f1033c4c031033f0ccfc003c4c03c003f03330000c00330cccc0c0fc
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300fccf0b3033cc03f30c200f08cccd303340ccd0c30833c2
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 3648239497
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd033340cf1003c4c0f1333c40cfc333f000fc000c0c03c303f0c031
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0cccf3333cc03f33c2cc0cc03c20c30b30c20cf080333
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 3648295497
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1300f4c03100ff00ffc003c43ff0300f033f0000c030f003fc000fc
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcfcc0cc300f0c33c30c200f080ffd00ff4c3fd33ff40fc2
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 3648311497
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f3f08c330f0b0fd330b3c2c3c703103c40fc00c303cc3f00fd
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 3648319497
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fd03ff4c0fd03fc4c03d00ff40ffc300c400fc000c0c03c00ff000f1
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0ffcc300f0c33c30f30cfcc0fc20c30803c2cc0cc0ff3
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 3715367497
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0ce30ccfc20f0b3c2033b0f1c0c40f103f003000f303cc3f0cc2
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 3721767497
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f1c3c70fc00c303c03f3031
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0ce30cc00e0f0b3c23f080ce
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 3724967497
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03103c70f103f30fc00c003cc0f0031
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc338c33003cfc233083c2cf080ce
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 3734567497
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x67812c8d100000194c08000466c8990000000ca04000322c899000139b2264003466c7c4000d39b1f10003000379400000000600cfa0000794000cc8b1f10cf50000281
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x67c6739b3019f39ce6cc067a5919b37d1e000120c067800050f019ec8ce6cc003323363e000d19cd8f8cfa000963e00013644c080678005a2a000c96458f80034e7363e
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72946434) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139ce339b2334b2339b2336322c025800240018000), (unpackWindows 4 3 5 0x33e8033c0030000), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72946434) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 3740967497
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x678005b2a33ec00258f800045913020000000ca04000006530200013644c08003466cac4000d39b2b10003000379400000000600cfb0000794000cc8b2b10cf50000281
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6ace739b3019e04b236c06ab2339b3000139b226c06aa5919b301ab19ce6cc067800050f0000c8b226c0034e73656000cc8cd95800346736567d9e000120c000466c89b
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 844699198) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139ce339b2334b2339b2336322c025800240018000), (unpackWindows 4 3 5 0x33ec033c0030000), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 844699198) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 3747367497
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f30b03103c70f1f0f00fc00c303c30f30fc
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fcfe30cfc3303fb0fecf08fc2ff08cfe
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 3753767497
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3083c2f008cf1f3c4cc203c70fcc0c703c00c303003f30f1
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f3ff83fecffbffe33f80fec3f8c3e3f0bfc2f0fbcfe
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 3756967497
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c333f083c2cf080fec3c703103c40fc00c303cc3f0cc2
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 3769767497
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c333f083c2cf080fec3c703103c40fc00c303cc3f0cc2
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 3776175497
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033cfc20f0b3c230cc00d03c70f1c3f0030c0f00fcc0c4cc2
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 3776191497
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c70fc00c303c03f3031
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033cfc233083c2cf08c33
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 3776223497
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103f30fc00c003cc0f0031
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033f3c2c308cc20f08fc2
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 3776231497
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203c70f100370fc00c303c03f3031
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033cfc233083c2cf08c33
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 3776303497
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033cfc20f0b3c230cc03d03c70f1c3f0030c0f00fcc0c4cc2
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 3840167497
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c2cf08fc203c70f100c00fcc3f3002
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 5184167497
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f3c23f0b00303c70f100c00fcc3f03c2
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 5248167497
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40fc00c003cc0f30fc
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300f3c2c308cc20f08fc2
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 5312167497
noncomputable def c2225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003303c3c2cf08fc203c70f100c00fcc3f0002
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2225t⟩
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  decide +kernel
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 5504175497
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c2c00cc0303f00f100c0c3000f00cd
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 5504183497
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c3c203340c2c00c03103c403c00c0c3003f000d
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 5504199497
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00c00f03c40cd00c0c3003f03c2
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 5504215497
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f3030f0b003c30c0fc03c433000c0c303cc00cd
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 5504223497
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03f033103c403c00c0c303cc033c
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303f3030f0b003300cf03
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 5504239497
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f303c00c303c30c0f10334f3000c0c3003f03c2
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 5504255497
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c2c00fc0303f00f100c0c3030f00fd
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 5504279497
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2c00c0f100c0c3003f00fd
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 5504295497
noncomputable def c2234tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcfd4db37e4d3f536cdf91ea80014ba87e9e0052ea21a78014ba882a00052ea0000366d99800008bb66600034db3794000000006000030003794000d76cde500678008ba8
noncomputable def c2234tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a0d9b67a0067d2ed9e87e9ed9b67a21a7b66d9e87aa0d9b67a34fd02977e454340a5df9150d5db37e433f576cdf934fd5db37e433f40a5df90067b66d9e8
noncomputable def c2234tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1446680147940) c2234tlll c2234tllr
noncomputable def c2234tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd76cdaf4cfd5db36bd33f536cdaf74fd4db36bd543536cdaf40004db3281000176cca060a852ed9e8869f4bb67a1ea852ed9e80000000ca040034db36bd
noncomputable def c2234tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x541576cf304cf50297cc1541536cf304cf55db3cc1d3d576cf30550d02976bd33d536cf304cfd02976bd543576cdaf400301176bdd3f40a5daf74f54db3cc1
noncomputable def c2234tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3641425213117) c2234tlrl c2234tlrr
noncomputable def c2234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2175353674216) c2234tll c2234tlr
noncomputable def c2234trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x869f4be74a9ea852f9d2a82a0d9e74a8067d2f9d2a7e9f4be74a9fa7b679d2a869ed9e74a8000366530254140a5f3040000065302019ed9e74a9ea83679d2a
noncomputable def c2234trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd3d4045e0dd5050117837d3d576ce0dd5055db383733d4045e0df4f54db3837541536ce0dd5050000a2333d4000100c067800050f33d536ce0dccf55db3837
noncomputable def c2234trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244207418666) c2234trll c2234trlr
noncomputable def c2234trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7aa08bb553e0a822ed54f019e8bb553dfa7a2ed54f869e8bb553e1a7b66d54f7aa0d9b553c067b66d54fd3d40a5e0dd50502978377e9ed9b553e0a8366d54f
noncomputable def c2234trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7aa0005157e0a8001455f82a0002157dfa7801455f869e005157f4f50000a535414000294dea852ed54f7e9f4bb553e1a7d2ed54f82a14bb553dea8000855f
noncomputable def c2234trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27870025039) c2234trrl c2234trrr
noncomputable def c2234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890403125303) c2234trl c2234trr
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3639182195905) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa5c08b8014bb6736ce976a2ed6cda00200018000), (unpackWindows 13 3 5 0x2a1ad3f467ea0a83d50869efd3c067aa0ad3d467a80030000), c2234t⟩
theorem c2234tlll_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlll.values = true := by
  decide +kernel
theorem c2234tllr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tllr.values = true := by
  decide +kernel
theorem c2234tll_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1446680147940) c2234tlll c2234tllr (by decide +kernel) c2234tlll_closed c2234tllr_closed
theorem c2234tlrl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlrl.values = true := by
  decide +kernel
theorem c2234tlrr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlrr.values = true := by
  decide +kernel
theorem c2234tlr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3641425213117) c2234tlrl c2234tlrr (by decide +kernel) c2234tlrl_closed c2234tlrr_closed
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2175353674216) c2234tll c2234tlr (by decide +kernel) c2234tll_closed c2234tlr_closed
theorem c2234trll_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trll.values = true := by
  decide +kernel
theorem c2234trlr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trlr.values = true := by
  decide +kernel
theorem c2234trl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244207418666) c2234trll c2234trlr (by decide +kernel) c2234trll_closed c2234trlr_closed
theorem c2234trrl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trrl.values = true := by
  decide +kernel
theorem c2234trrr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trrr.values = true := by
  decide +kernel
theorem c2234trr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27870025039) c2234trrl c2234trrr (by decide +kernel) c2234trrl_closed c2234trrr_closed
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890403125303) c2234trl c2234trr (by decide +kernel) c2234trl_closed c2234trr_closed
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3639182195905) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 5504311497
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2c00c0f100c0c3003f00fd
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 5504319497
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cc3c30c03cc003033f403c200f0c0cf1033f000f10fcc000300c0c00f30003f000fd
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 5577767497
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e033b00303c400200c00fc30c43c2
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 5587367497
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f303033b003c30cf3103c40fc00c033030c43c2
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 5609767497
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cf1f3c7c0230c7c3100c303003f00f1
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3ffbffec00fcfef0f80fe33f83fe
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 5612967497
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec00c0f100c00fc30c43c2
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 5625767497
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec00c0f100c00fc30c43c2
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 5651367497
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c40cfc003c430f130fc0cff0000c0c03003cc000fc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc3c333f0c300f00f380fce0c0083f0200f08c003
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 5654567497
noncomputable def c2243tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c2243tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73fc00c70fc0cf333c03f03fc
noncomputable def c2243tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2243tlll c2243tllr
noncomputable def c2243tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc4cf10fc40f10cc73313cc70f1
noncomputable def c2243tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308f020308302000b002300b302
noncomputable def c2243tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2243tlrl c2243tlrr
noncomputable def c2243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2243tll c2243tlr
noncomputable def c2243trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33830ecc3800e0f0b3c23f0b00e
noncomputable def c2243trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0030f3b3ce000cc03
noncomputable def c2243trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2243trll c2243trlr
noncomputable def c2243trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f3c3c30ccc30f0cfc3
noncomputable def c2243trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcc3cf0f033cccf
noncomputable def c2243trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c2243trrl c2243trrr
noncomputable def c2243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2243trl c2243trr
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2243t⟩
theorem c2243tlll_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tlll.values = true := by
  decide +kernel
theorem c2243tllr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tllr.values = true := by
  decide +kernel
theorem c2243tll_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2243tlll c2243tllr (by decide +kernel) c2243tlll_closed c2243tllr_closed
theorem c2243tlrl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tlrl.values = true := by
  decide +kernel
theorem c2243tlrr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tlrr.values = true := by
  decide +kernel
theorem c2243tlr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2243tlrl c2243tlrr (by decide +kernel) c2243tlrl_closed c2243tlrr_closed
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2243tll c2243tlr (by decide +kernel) c2243tll_closed c2243tlr_closed
theorem c2243trll_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trll.values = true := by
  decide +kernel
theorem c2243trlr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trlr.values = true := by
  decide +kernel
theorem c2243trl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2243trll c2243trlr (by decide +kernel) c2243trll_closed c2243trlr_closed
theorem c2243trrl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trrl.values = true := by
  decide +kernel
theorem c2243trrr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trrr.values = true := by
  decide +kernel
theorem c2243trr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c2243trrl c2243trrr (by decide +kernel) c2243trrl_closed c2243trrr_closed
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2243trl c2243trr (by decide +kernel) c2243trl_closed c2243trr_closed
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 5667367497
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4cfc00c303003f3cfc
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303cffef0083c20ffbffe
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 5683367497
noncomputable def c2245tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7f1fccd5b37ec33d56066ad9f055a1c00000ca07aadc000197d4019fccd5b37ec00000066ad998019fc00000ca00000000000180000060000379400006cd5b3794b71fc00000ca0
noncomputable def c2245tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcf00008e2a7aad000019af1000000006530200000ab6653027f1eacd5b3dd9000cf00019af1000000000328100000cd5b3281019eacd5b3dd955b8f00019af1
noncomputable def c2245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4008089358096880) c2245tll c2245tlr
noncomputable def c2245trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xb71ea0000040333d5600335e42e3d5600335e42019ea00000403e3f8fab67be2a00006003356be7aad000008e2a000cfab67be2a33f8fab67be2a7aadc003356be
noncomputable def c2245trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7aad00000056733d5600019857e3d560001985755b8f00000567000cf066ad54f33f8f066ad54f000cf0000050f019ea00335b377f1ea00335b37e3f8f066ad54f
noncomputable def c2245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1506373879727107) c2245trl c2245trr
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1508044622040618) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1900335cd5b3066ad0000300000), (unpackWindows 14 4 5 0x7aadc7f1fc019fce3d5633d567aad055b8fe3f8f33f8f000cf7f1ea019ea0000600000), c2245t⟩
theorem c2245tll_closed : every (GhostNGram.checkLocal c2245M c2245S 3) c2245tll.values = true := by
  decide +kernel
theorem c2245tlr_closed : every (GhostNGram.checkLocal c2245M c2245S 3) c2245tlr.values = true := by
  decide +kernel
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 3) c2245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4008089358096880) c2245tll c2245tlr (by decide +kernel) c2245tll_closed c2245tlr_closed
theorem c2245trl_closed : every (GhostNGram.checkLocal c2245M c2245S 3) c2245trl.values = true := by
  decide +kernel
theorem c2245trr_closed : every (GhostNGram.checkLocal c2245M c2245S 3) c2245trr.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 3) c2245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1506373879727107) c2245trl c2245trr (by decide +kernel) c2245trl_closed c2245trr_closed
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 3) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1508044622040618) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 5686567497
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02000b002cfc4cf10fc4ff103c43fccff00fc00c3030c3f30f1
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003c003c00c3fecf08fc2cffb00f
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 5824215497
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c40cfc003c7f33ccccf0f33c003f3f03ccccc3303c00cc00030cc0c3f0300ccc0333c
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3ffcf30c03cccf33c3cff0f33f3cff033300ccf03333334f0cdfc3340ccd00f08c0f3
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 5824295497
noncomputable def c2248tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x869e01d6ea1ea80075ba800015bb66600678075ba87e9e01d6ea00034db3794000d76cde520a4800018000000000601ea48000180000c000de50000366d998
noncomputable def c2248tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7e9ed9b67a21a7b66d9e8d3f43addf9150d0eb77e4019ed9b67a34fd5db37e4543576cdf9150d4db37e433f536cdf934fd4db37e433f576cdf90cfd0eb77e4
noncomputable def c2248tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244120894376) c2248tlll c2248tllr
noncomputable def c2248tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd3d4000ea955050003aa5000136cca040005db328133d4000ea95ea856ed9e882a15bb67a1fa7d6ed9e882a0d9b67a0067d6ed9e8869f5bb67a00000003281
noncomputable def c2248tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34fd0eb76bd54343addaf550d5db36bd000c3addaf4cfd0eb76bd000d76cdaf4cfd5db36bd33f536cdaf74fd4db36bd543536cdaf74fd5db36bd
noncomputable def c2248tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886781629) c2248tlrl c2248tlrr
noncomputable def c2248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106738530792) c2248tll c2248tlr
noncomputable def c2248trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19ed9e74a9fa7b679d2a54143adf30400000653020000d994c095055db3cc133d43adf304cf55db3cc1d3d536cf3055054db3cc1d3d576cf3074f50eb7cc1
noncomputable def c2248trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7aa0000143e0a8000050f33d4000120d5050000483019e000143e1a7d6f9d2a7aa15be74a8067d6f9d2a7aa0d9e74aa0a83679d2a7e9f5be74aa0a856f9d2a
noncomputable def c2248trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2312762793258) c2248trll c2248trlr
noncomputable def c2248trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x869ed9b553dea8366d54f54143ade0dc067b66d54f7e9ed9b553d5055db383733d43ade0dccf55db3837d3d536ce0dd5054db3837d3d576ce0df4f50eb7837
noncomputable def c2248trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ea8007555f82a001d557d50500038577e9e01d557e1a7807555f7aa15bb553e0a856ed54f019f5bb553dfa7d6ed54f869f5bb553f4f50003857
noncomputable def c2248trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244177483087) c2248trrl c2248trrr
noncomputable def c2248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890481883191) c2248trl c2248trr
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890481884353) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d6e01d6ed9cdb3addad9b40018000), (unpackWindows 13 3 5 0x2a1ad3f467ea0a83d50869efd3c067aa0ad3d467a80030000), c2248t⟩
theorem c2248tlll_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tlll.values = true := by
  decide +kernel
theorem c2248tllr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tllr.values = true := by
  decide +kernel
theorem c2248tll_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244120894376) c2248tlll c2248tllr (by decide +kernel) c2248tlll_closed c2248tllr_closed
theorem c2248tlrl_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tlrl.values = true := by
  decide +kernel
theorem c2248tlrr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tlrr.values = true := by
  decide +kernel
theorem c2248tlr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886781629) c2248tlrl c2248tlrr (by decide +kernel) c2248tlrl_closed c2248tlrr_closed
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106738530792) c2248tll c2248tlr (by decide +kernel) c2248tll_closed c2248tlr_closed
theorem c2248trll_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248trll.values = true := by
  decide +kernel
theorem c2248trlr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248trlr.values = true := by
  decide +kernel
theorem c2248trl_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2312762793258) c2248trll c2248trlr (by decide +kernel) c2248trll_closed c2248trlr_closed
theorem c2248trrl_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248trrl.values = true := by
  decide +kernel
theorem c2248trrr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248trrr.values = true := by
  decide +kernel
theorem c2248trr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244177483087) c2248trrl c2248trrr (by decide +kernel) c2248trrl_closed c2248trrr_closed
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890481883191) c2248trl c2248trr (by decide +kernel) c2248trl_closed c2248trr_closed
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890481884353) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 5824311497
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033303f3c2c3f43c23f080f1c3c40fc00c0c30c3f00fd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 5891367497
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c40fc00c003cc0f30fc
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03330cf0cecf08fc20338cce
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 5897767497
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc33b033003b3c23f080ce00080f1c3c70fc00c00fc30c43c2
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 5900967497
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0cc00fc338fc203380330f080f1c3c70fc00c00fc30c73c2
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 5913767497
noncomputable def c2253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff03f000c00f0c3c33f0
noncomputable def c2253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b3f103c70f10fc4ff1
noncomputable def c2253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2253tll c2253tlr
noncomputable def c2253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3ce00cf0cecf08fc203383ce
noncomputable def c2253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c2253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2253trl c2253trr
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2253t⟩
theorem c2253tll_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tll.values = true := by
  decide +kernel
theorem c2253tlr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tlr.values = true := by
  decide +kernel
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2253tll c2253tlr (by decide +kernel) c2253tll_closed c2253tlr_closed
theorem c2253trl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trl.values = true := by
  decide +kernel
theorem c2253trr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trr.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2253trl c2253trr (by decide +kernel) c2253trl_closed c2253trr_closed
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 5923367497
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc3103c70f103f30fc00c0c3cf0f0c31
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff3fb033f0cf0fe3f0bfc203f8cfe
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 5929767497
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0bc0233c7cf10f08c3103c40fc00c3030c3f30f1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc0fcff8ffefff8cfef3f80fe30fbc3ec3f83fe
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 5932967497
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033303c0fecf08fc2c3f80f1c3c70fc00c00fc30c43c2
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 5942567497
noncomputable def c2257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc23fc43f1cfc43c203c73fc30c70fc00c00fc0ff30f1
noncomputable def c2257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfc03f033003f3fec3f83fe00ccc0f
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2257t⟩
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  decide +kernel
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 5945767497
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033303c0fecf08fc2c3f80f1c3c70fc00c00fc30c43c2
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 5987367497
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130080f1c3c4cf1c3f0cfc00c303003f3cfc
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fffec0ccc0f0ffb3fecf08fc2ff08ffe
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 6006567497
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30083c2cfc4cf10fc4ff103c43fccff00fc00c3030c3f30f1
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfc03f033003f3fe3f083fe00ccc0f
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 6144175497
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2c0cc0f100c0cf003f03cd
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 6144183497
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f0f083cd030b033003403103c403c00c0cf003f00cd
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 6144215497
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ccff30c03cc03303f3403c230fcc0cf1033f000f10ffc0003003cc030f0003f003cd
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 6144255497
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f0f08ffdfff703303c4cfcf3f3cf000c0cf003f03fd
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 6211367497
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3cec0cccf100c00fc03c43c2
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 6217767497
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033303c00e03383ce33c400200c00fc03c43c2
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 6220967497
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c033c0cc00f33c43c200c00fc03c43ce
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
