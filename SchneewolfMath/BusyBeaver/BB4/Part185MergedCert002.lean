import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2268M : Machine 4 := unpackMachine4 6227367497
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ccff30c03cc03300f380fce30fcc3ff10c3c40cf1033f0003003cc000fc003c403c2
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 6233767497
noncomputable def c2269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f03f000c00f0c3c33f0
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08ff10c083f103c70f133c73f1
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2269tll c2269tlr
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00f00cf0330f383c2cf08fc2cf3b00f
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2269t⟩
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tll.values = true := by
  decide +kernel
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tlr.values = true := by
  decide +kernel
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 6236967497
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ccff30c03c0f3303f38c03330fcc03c2033c43ff1003c40030003f00cfc0c3c403ce
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 6243367497
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ffff83fe3ffb033f3c40f133c4cfc00c00fcf3f03c2
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 6249767497
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fffec0cc3fe33fbcfe3ff83c2f3c7c0203c4030c0c00fc33c7c3e
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 6252967497
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c0330ffb3fec0cf3c233c43c203c403003f30fcc3c4fc2
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 6259367497
noncomputable def c2274tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd3d540272d9e8019fa4e5b37e47e9fa4e5b37e433d540272d9e8000000272d99800000000001800000600003794000064e5b37947aa9a000097e4
noncomputable def c2274tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcfcb679d2a7aa9000009cd9000000006530200000cb6653027e9ea4e5b3cd1000004e5b3281000cf00009ca9019ea4e5b3cd15534f00009cd9
noncomputable def c2274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c2274tll c2274tlr
noncomputable def c2274trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcf0000050f019ea00000483a69f600000483552160000048333d5400139d42d3f4fcb679d2a00006001396be7aa9a001396bed3d5400139d42
noncomputable def c2274trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd3d5400009867d3f4f0272d54f33d5400009867000cf0272d54f7aa9000000b27019ea00139a377e9ea00139a3733f4f0272d54f
noncomputable def c2274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1498973651077927) c2274trl c2274trr
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 914036877663530) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1394e5b30272d000090000300000), (unpackWindows 14 4 5 0x7aa9a7e9fa019fad3d5433d547aa905534fd3f4f33f4f000cf7e9ea019ea0000600000), c2274t⟩
theorem c2274tll_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tll.values = true := by
  decide +kernel
theorem c2274tlr_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tlr.values = true := by
  decide +kernel
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c2274tll c2274tlr (by decide +kernel) c2274tll_closed c2274tlr_closed
theorem c2274trl_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274trl.values = true := by
  decide +kernel
theorem c2274trr_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274trr.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1498973651077927) c2274trl c2274trr (by decide +kernel) c2274trl_closed c2274trr_closed
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 914036877663530) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 6262567497
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0b3f133c43f13fc73fc03c70fc00c00fc0ff30f1
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c00fc03c0330ffb3fec0ccc0f
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 6265767497
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f083fe33c43c2cf0b3fc03c70fc00c00fc0ff30f1
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfc03cc0f00cf033003c0cf
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 6268967497
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcf00009ca97e9fa4e5b37e40000000003281000004e5b32817da9a000097e400000000001800000600003794000064e5b3794019fa4e5b37e4
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd3ed400139d4200006001396be7da9a001396be33ed400139d4200000000653027e9f64e5b3cd1b534f00009cd97da9000009cd900000cb665302
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28545667251409) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7da9000000b27000cf0000050f000000272d99bb534f00000b27a69f60000048333f4fcb679d5ad3f4fcb679d5a019ea00000483b521600000483
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd3ed40272d9ebd3ed40000986733ed40272d9ebd3f4f0272db4f7e9f600139a37000cf0272db4f33f4f0272db4f33ed400009867
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28544353933879) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 892470795610) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1394e5b30272d000090000300000), (unpackWindows 14 4 5 0x7da9a7e9fa019fa7e9f6019f6d3ed433ed47da90b534fd3f4f33f4f000cf0000600000), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28545667251409) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28544353933879) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 892470795610) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 6294567497
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f310ff33fc0cc733c03f303c00c003c0cf30fc
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf38fc2033b0ce33083c2c3c40c2c30b3c2
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f3ccccf33c0ccc330ccc0f3
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfcc3cf0fc03cc0f0c3c0cf
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 6326567497
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fccff00fc00c003cc0f30fc
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08cc20f080c20fc73f13fc70c2
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2279tll c2279tlr
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00fc0ccc33cff80fec3f83fe00cf00f
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 7756967497
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c73fc03c70fcccf00fc0ff303ccfc003cccc0030c0c0330c3c033c
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cf0f3f0cc0f033cf03cf38c033f08ff10f0b3c20f38cc3
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 7763367497
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40c3c003f00cfc30fc0cff0000c0c03003cc0003c
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0c00c3f030c03c03ce033c43ff100f080fce
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 7766567497
noncomputable def c2282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2282tll c2282tlr
noncomputable def c2282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cfc3300cf03330cc0f
noncomputable def c2282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2282trl c2282trr
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2282t⟩
theorem c2282tll_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tll.values = true := by
  decide +kernel
theorem c2282tlr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tlr.values = true := by
  decide +kernel
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2282tll c2282tlr (by decide +kernel) c2282tll_closed c2282tlr_closed
theorem c2282trl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282trl.values = true := by
  decide +kernel
theorem c2282trr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282trr.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2282trl c2282trr (by decide +kernel) c2282trl_closed c2282trr_closed
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 7772967497
noncomputable def c2283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f33f000f30f000c303003c03f0
noncomputable def c2283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c43fcccf00fcc3f33fc
noncomputable def c2283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2283tll c2283tlr
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333ccc3cc0cf033f0cc030f3b3cecf0b3f13fc43c23f08303
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2283t⟩
theorem c2283tll_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tll.values = true := by
  decide +kernel
theorem c2283tlr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tlr.values = true := by
  decide +kernel
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2283tll c2283tlr (by decide +kernel) c2283tll_closed c2283tlr_closed
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 7798567497
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c73fcc3f03fc03c433cccf003c00c3030c0f00fc
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cfc3300ccc3303cfc20ff83c2cfc4ff1cf0b3fe
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 7804967497
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c73fcc3f03fc03c433cccf003c00c3030c0f00fc
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcf0cfc3303cc03330c3fecf08fc2cff83c3
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 7808167497
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0fcf08cc20f08fc203c70fcc0c703c00c003c03f30f1
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 7872167497
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303f3c2c0083c23f0b0fc03c703c00c003c03f30f1
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 7936167497
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f000f3c23f0b003c3c70fc03c703c00c003c03f03c2
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 8384199497
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300f303cc3333343c2003c0fc03c7c3000c0c3000f00cd
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 8384215497
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3c00c3c3000f033c
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3ccc333337ccd0f0bc33
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 8384223497
noncomputable def c2291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f1f3f03fcfff000d
noncomputable def c2291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2291tll c2291tlr
noncomputable def c2291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c23337ccd3f343c2
noncomputable def c2291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c2291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2291trl c2291trr
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2291t⟩
theorem c2291tll_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tll.values = true := by
  decide +kernel
theorem c2291tlr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tlr.values = true := by
  decide +kernel
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2291tll c2291tlr (by decide +kernel) c2291tll_closed c2291tlr_closed
theorem c2291trl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291trl.values = true := by
  decide +kernel
theorem c2291trr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291trr.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2291trl c2291trr (by decide +kernel) c2291trl_closed c2291trr_closed
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 8384239497
noncomputable def c2292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c4ccdf3343fcfcf00fcf3f3ffc
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2292tll c2292tlr
noncomputable def c2292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf330f08c33f0cff33
noncomputable def c2292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2292trl c2292trr
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tll.values = true := by
  decide +kernel
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tlr.values = true := by
  decide +kernel
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292trl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trl.values = true := by
  decide +kernel
theorem c2292trr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trr.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2292trl c2292trr (by decide +kernel) c2292trl_closed c2292trr_closed
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 8384295497
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c03f03fcf0f033c00c3c3000f0f3c
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccf30cfc3333f7cfd0f08cf3
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 8384303497
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43f133f7ffcf3f03fc03c7f3c0cf0f3c30f0030f0c003cf0f00fc
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fff3303cccff3cfc3333cc3c23ff7ffd30ccff3
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 8384319497
noncomputable def c2295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c2295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00f133f7cfc3cf3f3c03f03fc
noncomputable def c2295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2295tll c2295tlr
noncomputable def c2295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc33fff43c230ccf33
noncomputable def c2295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f303fc0f3c3cccf
noncomputable def c2295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2295trl c2295trr
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2295t⟩
theorem c2295tll_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tll.values = true := by
  decide +kernel
theorem c2295tlr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tlr.values = true := by
  decide +kernel
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2295tll c2295tlr (by decide +kernel) c2295tll_closed c2295tlr_closed
theorem c2295trl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295trl.values = true := by
  decide +kernel
theorem c2295trr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295trr.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2295trl c2295trr (by decide +kernel) c2295trl_closed c2295trr_closed
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 8451367497
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f3f083c2cf08cce03c70fcf0c703c00c003c03f30f1
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 8457767497
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccce30ccfc20f0b3c2c03b0f1f0c40f103f003000f303cc3f0002
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8473767497
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf13cfc4f0f13c0c400f1033c40c3c003f00f30000c00330000f00cfc
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c3f330c0cc33330c03c30ce0cf38030e0300803c203c383fce
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 8476967497
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff13f3c4f3f1003c4f3313fcc4f0f13c0c400fc033f0003c000c00c30030f0fc31
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c3f0f00c3c300f0f03c330f0cccc30330f0cc33ce0c3383cce0ff383f33
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 8483367497
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc0f33fbcfe30cfc3103c7c3c00c003c03f03c2
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 8489767497
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203c4cf1f3c40fc00c303000f3c31
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fffe30cc3fef0f8cfef3f8ffe
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 8492967497
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cccfef3fbc3303c40fcf0c4c3c00c003cf0f03c2
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 8508967497
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc4f031003c40cf1030f000fc000c00f30000f00cfc
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0c03c3f0f00f3c303300f0830fe0fff83f33
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 8531367497
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c400f13c3c7ff3c0fcf0ff3c003f3f33c0ccf0f33c3c0f00030f00c0003cfc0f00f3c
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf3f3fcfcff0f3fc0ccf0f30cfcff3ce0cf38f3ce3c33bf00200f0bf00efc3383033
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 8540967497
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcbd800399932f639d678400000032815ef001ceb617bc4eb3ad800016644a040004ecc898000c00216f00030003794000000006017b30000180000d6645e5000359885bc
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3567662f019f3b3111c065ceccda3019e000103c0658000da3000c39d98bccbdd676c32019601cedb8000322530232f60000c08000006530232f639db0c8065ceb3b6e
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 875592899041) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b3b0e76acea39d67598073b3233b300018000), (unpackWindows 4 3 5 0x32f6032c0030000), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 875592899041) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 8547367497
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfcf3f00f130f3c3c00c303000f00fc
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc33303cffef0083c20ffbffe
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 8563367497
noncomputable def c2307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf0f033c3cf003c00c30300fc0c3c
noncomputable def c2307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4ffc33f3cfc0ff3ffc
noncomputable def c2307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2307tll c2307tlr
noncomputable def c2307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fff8c33f0cc3fe0f0bc3ef3f8ffe
noncomputable def c2307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3fcfff3303cccf
noncomputable def c2307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2307trl c2307trr
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307tll_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tll.values = true := by
  decide +kernel
theorem c2307tlr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tlr.values = true := by
  decide +kernel
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2307tll c2307tlr (by decide +kernel) c2307tll_closed c2307tlr_closed
theorem c2307trl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307trl.values = true := by
  decide +kernel
theorem c2307trr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307trr.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2307trl c2307trr (by decide +kernel) c2307trl_closed c2307trr_closed
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 8572967497
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0xc5180863630000d71918d8c0000180800000000c5013638000d23590d8e00035d97400001d3951404000600028d4436380025e34d0d8e001b78d3400019d39544500000000003003631800000c0000060000d11400001774e5460000674e28d44
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x8e034001b7a3e380d0006e37b8e03400097a3e38190000d25f8e03400038d2c01915dd38a578e03400098dec018d5dd3a32b006440000283c018d0000232b80d8c00006dba03630000090e80d8c00006c9863630d77603a0063400d7763800060d774e37
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 961627650) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd774001b0035dd3955dd3800090000c0000), (unpackWindows 6 3 6 0x18d8cd8e08e034018d000180000), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 961627650) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 8960175497
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c0f03c403003f000d
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 9152183497
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c70fc00c003c03f0031
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2300c3c2c0080c2c30b3c2
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 9216183497
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f100370fc00c003c03f0031
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300cfc2c3083c2cf08003
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 8960191497
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00083c203c403003f000d
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 9024199497
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 9088199497
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103f30fc00c003cc0f0031
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3f08003300c3c2030b0c2330b3c2
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 9152199497
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 9216199497
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 9472199497
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 8960215497
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c0f03c403003f000d
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 9088223497
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c00f3003cc30800c20c30803c2003c40031300c4c03c000c0003c003f0000d
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 9216223497
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xdc003400f1c00c4c031c03c400fcc03f3003c000c0003c300f00031
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03cc0030000f00030c00c03c2c0f0830c2c0308c0c2cc308c3c2
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 9664223497
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 9856223497
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303c0c20f08c3300c40f100c003c03f000d
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8960231497
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00083c203c403003f000d
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 9024239497
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 9088239497
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103f30fc00c003cc0f0031
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00cc030f0b3c2030b0c23308fc2
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 9152239497
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 9216239497
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 9472239497
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 9664239497
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03f03fc03c4cf000c0c303cc0ff0
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c03303343cd0f08333
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 9856239497
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33f0cc00d00c00fc03c43c2
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 9152255497
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c0c3030f30fc
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ffc2f00f3c2c3f70020f08fc2
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 9216255497
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c0c3030f30fc
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000f003f00cfc2c3f43c2cf0bfc2
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 9536255497
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd0f0bc0303f00f100c0c3030f003d
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 10176255497
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d03c4cfcf3f003df0f3cf030f3c3000c0c3033c00fc
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303c3c2f0cfc0f3ff7cfd0ff40fd3cf7f3d33f7ffd
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 8966663497
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c203380f100c00fc30c403d
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 8969863497
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c200380ce03c403d00c00fc30c4002
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 8979463497
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c03d0f080ce30c4f3100c033003f00f1
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 8985863497
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f133c40fc00c00f00fc03fc
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f38c0f333c3c200f433d0c080ce
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 8998663497
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe303c0fef0f43c233f80f100f4c3100c00fcf0c4c3d
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 9001863497
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233c7cf100f4c3100c303003f00f1
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 9005063497
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c203f80f100c00fc30c403d
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 9011463497
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c43fc00c03f003f0c31
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0fe00f433d0f083fe
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 9014663497
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c0fe0cf43c20ff8ff133c43f130c403003f03fc03c403d
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 9017863497
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c203f80f100c00fc30c403d
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 8963471497
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc020f083ce03c4cf100c303003f003d
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 8969871497
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce303c00e30083c20338cf100f40fc00c303003c4002
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 8979471497
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c40cfc003c430f130fc0cff0000c0c03003cc000fc
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f00f380fce0c03c3f02000f40c3d0c00803c2
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 8985871497
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cbb0e356c4000c38d5b10cbb0e356c432ec000db10cb946b1ab8b2e51ac6ae2cbb00036c4b2e401c6ae00090071ab832e401c6ae2cbb000018000000000600cbb0000180000c000da5000946b1ab8
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17658e358c9000038d63240658e358c932ed58a16d6cbb0e285b5000d58a16d6cbb56285b5000c38a16d4cbb00085b5b2ec00216d4000000328132ed58d5b12cbb56356c4000c00216d4cbb0e285b5
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895702724) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3007172e01971ac6c89765c6b1b22019601c6c880658000b225d960002c897658071b22000038ba468000006530200011ac4c0806580038d9019758d6325765d6358c95d96000e364000562e91a
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19b1ac515d766c6b1457019a01c515c066800040f5d9a000103d7668071457019758ba5680658e2e95a5d9638ba568cbb46b172eb2ec01c5cb800346b172eb2ed1ac5cb9765d62e95a
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874831615790) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90396873) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a8e358d6201c40018000), (unpackWindows 6 3 5 0x2cbb19765d96032c0030000), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895702724) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874831615790) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90396873) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 8995471497
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c4cf1f3c4cfc00c303003f3cfc
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffe303c3c2f0f4c02f0083fe
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 8998671497
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf100f7c3df0c40f100c303003f0cf1
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3fe3ffbffef0f8cfe300bc020f0bcfe
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 9001871497
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300bcf100f40f100c303003f0cf1
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cffefffbcfe0f0bc3e33f83fe
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 9014671497
noncomputable def c2352tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32e8f8bdb128ba3e2f6c432e838bdb128ba0e2f6c4000cf8bdb10cba00036c4a2e8000db128ba000018000000000600cba0000180000c000da500030e2f6c4
noncomputable def c2352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2e8f8c96d406580038d1a2e838c96d40033e325b532e8f8c96d68ba00085b5000c38c96d400300085b5000038be2640003e2f89932e800216d4cba0e325b5
noncomputable def c2352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2352tll c2352tlr
noncomputable def c2352trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2e801c5eb800345f17ae5d16000288800300717ae32e801c5eb80000065302000117c4c08065be2f8d1019638be3457458e2f8d15d16f8be3440658000a22
noncomputable def c2352trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66c5f193f5d1b17c64fd746800040f019a01c64fd746807193f019717c6929745c5f1a4aa2e917c5eb80658071a4a5d1601c6928066800040f
noncomputable def c2352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874636056494) c2352trl c2352trr
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599204243665) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22f880717c5e38bc0018000), (unpackWindows 6 3 5 0x28ba19745d16032c0030000), c2352t⟩
theorem c2352tll_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tll.values = true := by
  decide +kernel
theorem c2352tlr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tlr.values = true := by
  decide +kernel
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2352tll c2352tlr (by decide +kernel) c2352tll_closed c2352tlr_closed
theorem c2352trl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trl.values = true := by
  decide +kernel
theorem c2352trr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trr.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874636056494) c2352trl c2352trr (by decide +kernel) c2352trl_closed c2352trr_closed
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599204243665) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 9152279497
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303f3c2c0083c23f0b0f100f70fc00c00fc03c703d
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 9216279497
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f000f3c23f0b003c0f70f100f70fc00c00fc03c43c2
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8960295497
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f0cf43c23c3c0f10fc40fc00c00f00ff003d
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 8960303497
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c0f03c403003f003d
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 9088311497
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2300c3c2030b0c2330b3c2
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 9152311497
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c003cc0f30fc
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2300c3c2030b0c2330b3c2
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 9216311497
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c003cc0f30fc
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000f003300f3c2c308cc20f08fc2
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 9856311497
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c230cfc3303c403d00c003c03f00c2
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 9088319497
noncomputable def c2361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f080c303c403003f003d
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2361t⟩
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  decide +kernel
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 9216319497
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3030800c2c0308003d003c700f1c00f70031c03f00031300f00030000f3003c003f0c031
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0003f000fc030f30030030cc0c33000c0003c000f03c2cc30803c230f083003
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 9472319497
noncomputable def c2363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c0c30c083c2303c03d03c43f103f003003c03f00ff033d
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2363t⟩
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  decide +kernel
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 9664319497
noncomputable def c2364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fcf0f033c3cf3ff000f3f3000c3c30f3c0c3c
noncomputable def c2364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f7c3d0cf4f3d03c403d0ff3ffc0cc4c3d
noncomputable def c2364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2364tll c2364tlr
noncomputable def c2364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf33fccc0f30f08c333ff7ffd030bc33
noncomputable def c2364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0fffccc0ff03c0cf
noncomputable def c2364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2364trl c2364trr
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2364t⟩
theorem c2364tll_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tll.values = true := by
  decide +kernel
theorem c2364tlr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tlr.values = true := by
  decide +kernel
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2364tll c2364tlr (by decide +kernel) c2364tll_closed c2364tlr_closed
theorem c2364trl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364trl.values = true := by
  decide +kernel
theorem c2364trr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364trr.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2364trl c2364trr (by decide +kernel) c2364trl_closed c2364trr_closed
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 9728319497
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d0f0f4f03d030f4fc3d000f40331003c400fc000c0033c033f0303d
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c00cf0f03c330f0c33c0cf30f3cc00f30330803c20c3cc300f
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 9856319497
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f080f303c403003f003d
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 10112319497
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f080f303c403003f003d
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 10243367497
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x38c0f03c403003f03c2
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 10374567497
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40fc00c003cc0f30fc
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003b00e300f3c2c308cc20f08fc2
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 10438567497
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1c3c70fc00c003c03f0031
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00e300cfc2c3083c2cf0800e
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 10502567497
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c203c70f1030b0fc00c003c03f0031
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300f00ecf08fc20038003
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 10249767497
noncomputable def c2372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800e03c403003f0002
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2372t⟩
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  decide +kernel
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 10380967497
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03103c70f103f30fc00c003cc0f0031
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc038003300cfc233083c2cf0800e
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 11020967497
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c00e033803303c400200c00fc30c43c2
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 11340967497
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003803303c403003f03c2
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 10259367497
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x38c0f03c403003f03c2
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 10326567497
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3103c70f130c4331cff0031c0c7331
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e033800ec03830e0f0b3c2030b0c23308fc2
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc30f3b3ce300cfc3
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 10390567497
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c00f300300f0830c2cc308000e003c40031300c4c03c000c0003c003f000c2
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 10454567497
noncomputable def c2379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff033cccf00fc0fc003c00c033003c303c
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f10cc733100c703130c4f31
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2379tll c2379tlr
noncomputable def c2379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc38fc2003b00e33083c2cc080c2c30b3c2
noncomputable def c2379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc3c33b3ce300cfc3
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2379t⟩
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tll.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tlr.values = true := by
  decide +kernel
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trl.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trr.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 10518567497
noncomputable def c2380tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c2380tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73fc00c70fc0cf333c03f03fc
noncomputable def c2380tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2380tlll c2380tllr
noncomputable def c2380tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc4cf10fc40f10cc73313cc70f1
noncomputable def c2380tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308f020308302000b002300b302
noncomputable def c2380tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2380tlrl c2380tlrr
noncomputable def c2380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2380tll c2380tlr
noncomputable def c2380trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33830ecc3800e0f0b3c23f0b00e
noncomputable def c2380trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0030f3b3ce000cc03
noncomputable def c2380trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2380trll c2380trlr
noncomputable def c2380trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f3c3c30ccc30f0cfc3
noncomputable def c2380trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcc3cf0f033cccf
noncomputable def c2380trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c2380trrl c2380trrr
noncomputable def c2380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2380trl c2380trr
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2380t⟩
theorem c2380tlll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlll.values = true := by
  decide +kernel
theorem c2380tllr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tllr.values = true := by
  decide +kernel
theorem c2380tll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2380tlll c2380tllr (by decide +kernel) c2380tlll_closed c2380tllr_closed
theorem c2380tlrl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlrl.values = true := by
  decide +kernel
theorem c2380tlrr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlrr.values = true := by
  decide +kernel
theorem c2380tlr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2380tlrl c2380tlrr (by decide +kernel) c2380tlrl_closed c2380tlrr_closed
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2380tll c2380tlr (by decide +kernel) c2380tll_closed c2380tlr_closed
theorem c2380trll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trll.values = true := by
  decide +kernel
theorem c2380trlr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trlr.values = true := by
  decide +kernel
theorem c2380trl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2380trll c2380trlr (by decide +kernel) c2380trll_closed c2380trlr_closed
theorem c2380trrl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trrl.values = true := by
  decide +kernel
theorem c2380trrr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trrr.values = true := by
  decide +kernel
theorem c2380trr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c2380trrl c2380trrr (by decide +kernel) c2380trrl_closed c2380trrr_closed
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2380trl c2380trr (by decide +kernel) c2380trl_closed c2380trr_closed
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 11158567497
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303c3c20038c3300c40f100c003c03f00c2
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 10265767497
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800e03c403003f0002
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 10396967497
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03103c70f103f30fc00c003cc0f0031
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00cc033f0800e33083c2cf0b00e
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 11036967497
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c4cf13fc4c3100c00fc0ff0f31
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0330c380ce0f38333
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 11356967497
noncomputable def c2385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003803303c403003f03c2
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2385t⟩
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  decide +kernel
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 10275391497
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c200f80f100c0c3003f00cd
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 10275399497
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c200f800f03c40cd00c0c3003f0002
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 10275415497
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0cd0f0803e3cc00fc00c0c300cc00f1
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 10275431497
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc00fc0ff0cf000c0c3003c03f0
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cf8c0f333c3c203343cd0c0803e
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 10275471497
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e303c03ef3f43c230f80f103f7c3000c0c3003f0cfd
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 10275479497
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c200f80f100c0c3003f00fd
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 10275495497
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc0ff03f000c0c3033c0ff0
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c03e03f43fd0f0833e
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 10275503497
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c03e0ff43c20cf83f10ff00f13fc003030c0cf003f00fd
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 10275511497
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c200f80f100c0c3003f00fd
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 10278591497
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3f803ecf08fc2c0fb002c3c4c0d30c403003f30fc03c43c2
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 10278631497
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0803e03f80f100c00fc30c4c0d
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 10278639497
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c3c200f80fe03c4c0d00c00fc30c4002
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 10278663497
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe303c0fe0f0803e33f80f130f4c3100c00fcf0c7c3d
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 10278671497
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4cf1f3c4c3d30c7c3100c303003f00f1
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe303fcfe0ff8ffef0f80fef0083c200f8cfe
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 10278695497
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0803e03f80f100c00fc30c4c3d
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 10278703497
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f13fc4c3d30c40f100c00fc0ff0cf1
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3fe303cccf00f833e0ff4ffd0f080fe
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 10278711497
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0803e03f80f100c00fc30c4c3d
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 10278719497
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4cfd33c43f13fc43fc30c43f000c00f003f00f1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cc0f033cccf0cf80fe0c083c200f83fe
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 10281767497
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcf130080f100c303003f0cf1
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cffefffbcfe00fbc3e33f83fe
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 10412967497
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0f8c033f083c2cf0803ec3c703103c40fc00c303cc3f0cc2
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 11052967497
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cccfef3fbc3330f83c200fbc3100c00fc03c7c3e
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 10291367497
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f00f833e3c3c0f10fc40fc00c00f00ff03c2
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 10294567497
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c0f03c403003f03c2
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 10425767497
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e300cfc233083c2cf0803e
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 11388967497
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f0cf80f33c3c3f10f083fc00c00fc03c403e
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 11584167497
noncomputable def c2411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000c00f03c403003f03c2
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2411t⟩
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  decide +kernel
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 11648167497
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03103c70f103f30fc00c003cc0f0031
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03003f00f3f0800333083c2cf0b003
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 11712167497
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c00200c00fc03c43c2
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 11968255497
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40fc00c40f100f0c3c00c0c30f0c3c3c
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f03083c203f4cfdf3f4003
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 12032167497
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c00200c00fc03c43c2
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 12224215497
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0f08033003c0fc03c433000c0c303cc00cd
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 12224223497
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fc00f3c3c0cf3f30f3c3c3000c0c303cc3ff0
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340cdf03430d3c340f100340310ff3ffc0cc4c0d
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fccc3c200cffcdf334fcd0308c33
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff03c30fffcc00f303cf0f
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 12224231497
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103f03fc03c40f000c0c303cc03f0
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0c083c200ccc0f
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 12224295497
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc43fc03c43f000c0c303cc00fc
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cc0f0f08033003c30f
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 12224303497
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cc0f00cc00f0c3c0fd03c43f103f003030c0f300ff03c2
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 12224311497
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f08033003c0f100c0c3003f00fd
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 12291367497
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc3103c70f103f30fc00c003cc0f0c31
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33003f00f33380333f080cec33b033
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 12297767497
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c00e033803303c400200c00fc30c43c2
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 12300967497
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0338033003c0f100c00fc30c43c2
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 12307367497
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0338033003cf3103c40fc00c033030c43c2
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 12313767497
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c4f3103c40fc00c00f00fc03fc
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0f080ce00ccc0f
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 12316967497
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c4cf13fc4c3100c00fc0ff0f31
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0f380330cccc0f
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 12323367497
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ff0cc00ff3f80fe33f803303c4c31f0c7c3c00c0c3c03f03c2
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 12329767497
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf1f0083c230c40f100c303003f0cf1
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffff8033003c3fe03f8cfef3f8ffe
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 12332967497
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003c0f100c00fc30c43c2
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 12339367497
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f3103c43fc00c03f003f0c31
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cc0f03f8033003c30f
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 12342567497
noncomputable def c2432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cc0f00cc00f0c3c3c203c43f130c403003f03fc3cc40fe
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2432t⟩
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  decide +kernel
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 12345767497
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003c0f100c00fc30c43c2
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 12371367497
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc40fc0ff00f1ccc30f000c30300cc33f0
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00f3c083c20f38c0f
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 12387367497
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0330f083fe003c0f133c40fc00c303033f0c02
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2436M : Machine 4 := unpackMachine4 12403367497
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc40fc0ff00f1c3c03f000c3030ccc33f0
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0f0ff80333008f020f0800f
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 12406567497
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc43fc03c4cf1c3c33f000c3030ccc00fc
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00f3c083c20ff8c0f
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 12608167497
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00cc00f03c403003f03c2
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 14208175497
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3f08c030f08ccd330b3c203c70fcc0c703c00c3c3003f30f1
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 14272175497
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3fcf0b0020f08fc2c3c70fc03c703c00c3c3003f0ccd
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 14528175497
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3f08c030f0b00d33373c2c3c70fc03c703c00c3c3003f000d
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 14272183497
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d00c40f1c3c40fc00c3c3000f30fc
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc2300c3c2c0080c2c30b3c2
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 14083391497
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c3f0f0b3c23f080f1c3c40fc00c3c30c3f0ccd
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 14089791497
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e30ff3c200083c23f080f1c3c40fc00c3c30c3f0ccd
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 14099391497
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30fcccd0f0800e03f00f100c0c30f0c00cd
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 14105791497
noncomputable def c2446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16f84d9aba05be13bcee816f86af3ba05be00bcee80cf8334cba05be0cd32e816f832f3ba033e179b2e80cf80000ba05be00002e816f5800018000000000600cf58000180000c000de516f85e6cba0
noncomputable def c2446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcf5cd977cc33d6005df316f580177cc5bd7a66aec16f5cd9abb00029366aec000a699abb05bd7abceec16f5cef3bb000293bceec16f5b2f3bb05bd60bceec000a02f3bb00028cbceec000a6af3bb0
noncomputable def c2446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578511215520) c2446tlll c2446tllr
noncomputable def c2446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eb78003c2d0000000ca040678003c2d33d6cd32fa0cf5de6cbe85bd779b2fa16f5b34cbe833d6cd5df316f5de777cc000ccd5df300035e777cc33d7a65df316f5e9977cc33d779ddf316f5b3577cc
noncomputable def c2446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7adecd5e7040005e779d17adfa65e705eb7cd979c1019fa65e705eb7de779c17ade005e705eb7b357c2d019e005e705eb7e997c2d7adf365f0b4067e997c2d7adf79df0b4067cd979c1
noncomputable def c2446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27864431661) c2446tlrl c2446tlrr
noncomputable def c2446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577810753484) c2446tll c2446tlr
noncomputable def c2446trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x332f363e33d60bcd8f96f582f363e7adecd334b9eb7de6cd2e019ecd334b800302f363e0000cd328696fc000040e000179b28680006af330200000194c080004ef330233f00001038067de6cd2e
noncomputable def c2446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5bf179b1178cfc334c45e5bd7a6698f8003699a63e33d7a6698f8cfc5e6c45e33d736698f96f5eaf363e000d36698f96f5cef363e5bd6cbcd8f8cf5cef363e33d7abcd8f96f5cd9a63e
noncomputable def c2446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890588051006) c2446trll c2446trlr
noncomputable def c2446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x67800058f7adf79a2189eb7b348862019fa622188067cd888627adf3622189eb7e988862019e00221896fc4d9a45e5bf1a6691796fc4ef345e5bf00bcd1796fc32f345e5bf1abcd179eb78008862
noncomputable def c2446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19fa66977deb7e99a5df019f366977c067eaf35df7adfabcd77deb7cd9a5df019f3bcd77c067b2f35df7adecbcd77c06782f35df7adf79b177deb7b34c5df7ade0bcd77deb7cef35df
noncomputable def c2446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842209759) c2446trrl c2446trrr
noncomputable def c2446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579528012894) c2446trl c2446trr
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53836241) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1a66a6cd3357bcefa65e6cb8017d5e73bcd97982f3669979b00018000), (unpackWindows 6 3 5 0x1eb780cf5bd667ac0030000), c2446t⟩
theorem c2446tlll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlll.values = true := by
  decide +kernel
theorem c2446tllr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tllr.values = true := by
  decide +kernel
theorem c2446tll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578511215520) c2446tlll c2446tllr (by decide +kernel) c2446tlll_closed c2446tllr_closed
theorem c2446tlrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrl.values = true := by
  decide +kernel
theorem c2446tlrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrr.values = true := by
  decide +kernel
theorem c2446tlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27864431661) c2446tlrl c2446tlrr (by decide +kernel) c2446tlrl_closed c2446tlrr_closed
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577810753484) c2446tll c2446tlr (by decide +kernel) c2446tll_closed c2446tlr_closed
theorem c2446trll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trll.values = true := by
  decide +kernel
theorem c2446trlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trlr.values = true := by
  decide +kernel
theorem c2446trl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890588051006) c2446trll c2446trlr (by decide +kernel) c2446trll_closed c2446trlr_closed
theorem c2446trrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrl.values = true := by
  decide +kernel
theorem c2446trrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrr.values = true := by
  decide +kernel
theorem c2446trr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842209759) c2446trrl c2446trrr (by decide +kernel) c2446trrl_closed c2446trrr_closed
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579528012894) c2446trl c2446trr (by decide +kernel) c2446trl_closed c2446trr_closed
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53836241) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 14115391497
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03ec0fb3c233343c23f080cd03c70f103f003030c3c30c3f30cd
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 14118591497
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c70fc00c3c3003f0c31
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8fc2c0083c2cf0b03e
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 14121791497
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008ccd33c7cf1f3370fc03c7c3000c303003f30f1
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c3f0ffb3fe3ffbc3e33fbfc2cf08fc2c0fbcfe
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 14131391497
noncomputable def c2450tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x9e5009bda219717ef689677f1b58259c9c6d605e17f1b582194026f680062718d4001b18d73c18d00975225440003000000000c00d2c00030000600334517849c6d60
noncomputable def c2450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x67dda97465f1b6885865003691463400d22d00625d50d679400da45000003140578717e5c4967c5f97117840265c4197c5f7680019fc63a8967009971000318cf19
noncomputable def c2450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170038652776) c2450tll c2450tlr
noncomputable def c2450trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x5e82717eda569fc5fb61aac5fc5da56800090e194009c5da5689c5fb60008cf180a7971b5a9d0000c5180a59dfbd89596726f6255785fbd895865c6d6a74d4800090e
noncomputable def c2450trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x65c9c618f1977f1863e195fc677f8652719dfe7949c677f9e57f19dfc634000b0f865000449e16317f1be858009c6fa7600271be9d8c5fc6fa794001127
noncomputable def c2450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101501919158) c2450trl c2450trr
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101009053845) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x7f1271c63c5f009003000), (unpackWindows 8 2 6 0x9679e58655e119718d006000), c2450t⟩
theorem c2450tll_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tll.values = true := by
  decide +kernel
theorem c2450tlr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tlr.values = true := by
  decide +kernel
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170038652776) c2450tll c2450tlr (by decide +kernel) c2450tll_closed c2450tlr_closed
theorem c2450trl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trl.values = true := by
  decide +kernel
theorem c2450trr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trr.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101501919158) c2450trl c2450trr (by decide +kernel) c2450trl_closed c2450trr_closed
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101009053845) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 14134591497
noncomputable def c2451tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efbd6357c4000c98b5f30cfba6357c4bbee98d5f10cfbd6357c4000c000de50cfb80097c400000000600cf58000180bbee0000602efb80097c4
noncomputable def c2451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6780098e17dde0026385f77a62dc5d019f58b7175f77d62dc5d019e000f0b5f778003c5d0000000ca04000262d999000158b6664067a62dc5d
noncomputable def c2451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895670220) c2451tll c2451tlr
noncomputable def c2451trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcfc46b1ab6bbf11ac6adaefc000048e33f004c6adaefc0131ab600000194c0800045b33027dde98d6384067d6358e17ddf58d6384cfc000048e
noncomputable def c2451trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f778131bd77ddf1ac6f5df778000ba7019e04c6edc067c6b1bb733ef1ac5afaefbc6b16be33ee04c5afaefb81316be000d1ac5af8067800058f
noncomputable def c2451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806557374) c2451trl c2451trr
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27823134945) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56354c6b1ac4098d62d4c5a00240018000), (unpackWindows 6 3 5 0x2efb99f77dde033c0030000), c2451t⟩
theorem c2451tll_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tll.values = true := by
  decide +kernel
theorem c2451tlr_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tlr.values = true := by
  decide +kernel
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895670220) c2451tll c2451tlr (by decide +kernel) c2451tll_closed c2451tlr_closed
theorem c2451trl_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451trl.values = true := by
  decide +kernel
theorem c2451trr_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451trr.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806557374) c2451trl c2451trr (by decide +kernel) c2451trl_closed c2451trr_closed
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27823134945) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 14080199497
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03fc0ff3c233343c23f080cd03c70f103f003030c3c30c3f30cd
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 14208215497
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c40cfc003c40f3c3f3c0033c003f0f33000cc033300f0c000300c0c0f0303f0c0f0f0
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc303f0f0fc3cc300f0830c30cf0c3ccd03334cccd30334cc0d30c3400cd0c33433cd
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2455M : Machine 4 := unpackMachine4 14464215497
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33343c2330c0fc00c3c300cf00f1
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 14528215497
noncomputable def c2456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430dfff00f103f3cfc0ff000d
noncomputable def c2456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2456tll c2456tlr
noncomputable def c2456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fc033c0ff03ff343c23337ccd3f34c03
noncomputable def c2456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c2456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2456trl c2456trr
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2456t⟩
theorem c2456tll_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tll.values = true := by
  decide +kernel
theorem c2456tlr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tlr.values = true := by
  decide +kernel
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2456tll c2456tlr (by decide +kernel) c2456tll_closed c2456tlr_closed
theorem c2456trl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trl.values = true := by
  decide +kernel
theorem c2456trr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trr.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2456trl c2456trr (by decide +kernel) c2456trl_closed c2456trr_closed
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 14656215497
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfff00f13337cfc3cf3f3c03f03fc
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2457tll c2457tlr
noncomputable def c2457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0fc033f37fcd0f0bf03
noncomputable def c2457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2457trl c2457trr
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457trl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trl.values = true := by
  decide +kernel
theorem c2457trr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trr.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2457trl c2457trr (by decide +kernel) c2457trl_closed c2457trr_closed
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 14784215497
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33cfcf30f08ccdf337c3303f0f3cfcf3c3c00c3c300cf00f1
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 14976215497
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cfccd0f0bcf303c7f3c03f033c00c3c303cf0ccd
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 15104215497
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00c3c30f0f3f3c
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f0f0bc3303c4ccdf334cf3
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 15168215497
noncomputable def c2461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0f0f3f3000c3c300cc3cf0
noncomputable def c2461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f133343fcfcf00fcf3f3ffc
noncomputable def c2461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2461tll c2461tlr
noncomputable def c2461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3cfc333f37fcd0f0bf33
noncomputable def c2461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2461trl c2461trr
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461tll_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tll.values = true := by
  decide +kernel
theorem c2461tlr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tlr.values = true := by
  decide +kernel
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2461tll c2461tlr (by decide +kernel) c2461tll_closed c2461tlr_closed
theorem c2461trl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461trl.values = true := by
  decide +kernel
theorem c2461trr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461trr.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2461trl c2461trr (by decide +kernel) c2461trl_closed c2461trr_closed
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 15296215497
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103f0cfcf3f0f3c00c3c300cf3f3c
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3fffcf3f3343c233ccc3f
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 14464223497
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f1f3f03fcfff000d
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03330cc03f00cf03ff340c23337ccd3f343c2
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 14528223497
noncomputable def c2464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2464tll c2464tlr
noncomputable def c2464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fc033c0ff0303083c2f334fcdff34c03
noncomputable def c2464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c2464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2464trl c2464trr
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2464t⟩
theorem c2464tll_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tll.values = true := by
  decide +kernel
theorem c2464tlr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tlr.values = true := by
  decide +kernel
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2464tll c2464tlr (by decide +kernel) c2464tll_closed c2464tlr_closed
theorem c2464trl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trl.values = true := by
  decide +kernel
theorem c2464trr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trr.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2464trl c2464trr (by decide +kernel) c2464trl_closed c2464trr_closed
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 14656223497
noncomputable def c2465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cfcf003c3fc3ff0f0f3f3033c3c3000c0c303cc3cf0
noncomputable def c2465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3037c0d0c3433103c7ffcf3f03fc00c400d
noncomputable def c2465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2465tll c2465tlr
noncomputable def c2465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ccc3300fc033c0ffcd03083cd3337ccd3f343c2
noncomputable def c2465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc03f3f0ffc330fcf3f
noncomputable def c2465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2465trl c2465trr
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2465t⟩
theorem c2465tll_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tll.values = true := by
  decide +kernel
theorem c2465tlr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tlr.values = true := by
  decide +kernel
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2465tll c2465tlr (by decide +kernel) c2465tll_closed c2465tlr_closed
theorem c2465trl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465trl.values = true := by
  decide +kernel
theorem c2465trr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465trr.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2465trl c2465trr (by decide +kernel) c2465trl_closed c2465trr_closed
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 14784223497
noncomputable def c2466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2466tll c2466tlr
noncomputable def c2466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2466trl c2466trr
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2466t⟩
theorem c2466tll_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tll.values = true := by
  decide +kernel
theorem c2466tlr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tlr.values = true := by
  decide +kernel
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2466tll c2466tlr (by decide +kernel) c2466tll_closed c2466tlr_closed
theorem c2466trl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466trl.values = true := by
  decide +kernel
theorem c2466trr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466trr.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2466trl c2466trr (by decide +kernel) c2466trl_closed c2466trr_closed
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 14976223497
noncomputable def c2467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2467tll c2467tlr
noncomputable def c2467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2467trl c2467trr
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tll_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tll.values = true := by
  decide +kernel
theorem c2467tlr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tlr.values = true := by
  decide +kernel
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2467tll c2467tlr (by decide +kernel) c2467tll_closed c2467tlr_closed
theorem c2467trl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trl.values = true := by
  decide +kernel
theorem c2467trr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trr.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2467trl c2467trr (by decide +kernel) c2467trl_closed c2467trr_closed
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 15104223497
noncomputable def c2468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f10ff0ffcfff000d
noncomputable def c2468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2468tll c2468tlr
noncomputable def c2468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c23337ccd3f343c2
noncomputable def c2468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2468trl c2468trr
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468tll_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tll.values = true := by
  decide +kernel
theorem c2468tlr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tlr.values = true := by
  decide +kernel
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2468tll c2468tlr (by decide +kernel) c2468tll_closed c2468tlr_closed
theorem c2468trl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468trl.values = true := by
  decide +kernel
theorem c2468trr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468trr.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2468trl c2468trr (by decide +kernel) c2468trl_closed c2468trr_closed
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 15168223497
noncomputable def c2469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337c0d0c34f0d03c400dfff00310cc4c0d
noncomputable def c2469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2469tll c2469tlr
noncomputable def c2469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c2f3343cd3f343c2
noncomputable def c2469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2469trl c2469trr
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tll_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tll.values = true := by
  decide +kernel
theorem c2469tlr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tlr.values = true := by
  decide +kernel
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2469tll c2469tlr (by decide +kernel) c2469tll_closed c2469tlr_closed
theorem c2469trl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469trl.values = true := by
  decide +kernel
theorem c2469trr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469trr.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2469trl c2469trr (by decide +kernel) c2469trl_closed c2469trr_closed
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 15296223497
noncomputable def c2470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fcf0f033c3cf3ff000f3f3000c3c30f3c0c3c
noncomputable def c2470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c3400d3037c0dfff0031f3f03fc3ff00f1
noncomputable def c2470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2470tll c2470tlr
noncomputable def c2470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fccc0c20f08fcd3337ccdff34c33
noncomputable def c2470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3fffccc3ff0fc0ff
noncomputable def c2470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2470trl c2470trr
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470tll_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tll.values = true := by
  decide +kernel
theorem c2470tlr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tlr.values = true := by
  decide +kernel
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2470tll c2470tlr (by decide +kernel) c2470tll_closed c2470tlr_closed
theorem c2470trl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470trl.values = true := by
  decide +kernel
theorem c2470trr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470trr.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2470trl c2470trr (by decide +kernel) c2470trl_closed c2470trr_closed
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 14086631497
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c20c380f100c3c3003f0ccd
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 14099431497
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f00cfc3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0f0e0c0fc3c3f0ff3403c20c3343ccd0cf34030e
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 14105831497
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc003c4f3f03ffc000fc03cc0f0f0000c0f03000cc0fcf0
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc0f0e0c0fc333f0300803c20c33433cd0ff34030e
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 14115431497
noncomputable def c2474tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x969003ad727a400eb5c9616ed6d4258435db509e10d76d42785bb5b500065db953064400d738a5f0035ce2b240003000000000c00b240003000060032c5001ad6e54c
noncomputable def c2474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x5db4cc4002d6d33118b00338967a6d6e7b400000314069ac00ce259e95db9ed0031bb5b709695db9ed068ed6ed601a35dbb58297ed6ed6000c0d76dc25a6d6e7b4
noncomputable def c2474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178198605152) c2474tll c2474tlr
noncomputable def c2474trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xb5c306801833912e0006d31808019bb5c8d0000c51808001770c1a1a5b5b621469576d885a675db62165a5bb547d9690d751f67a435d47d9e96ed51f699ed6d885
noncomputable def c2474trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x1a56eda5be99dbb696f1a50d7a5bc62c00090fa6b000243e99c35e96f9690ce7eb8696d521a6a67b5486986957521a69696d87e7a7a5b61f9ea675d4869a7a4339fae
noncomputable def c2474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 431367062) c2474trl c2474trr
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 406182981) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x6edb5b5db0d7003000), (unpackWindows 8 2 6 0xa6b9e9969a671a518b006000), c2474t⟩
theorem c2474tll_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tll.values = true := by
  decide +kernel
theorem c2474tlr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tlr.values = true := by
  decide +kernel
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178198605152) c2474tll c2474tlr (by decide +kernel) c2474tll_closed c2474tlr_closed
theorem c2474trl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474trl.values = true := by
  decide +kernel
theorem c2474trr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474trr.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 431367062) c2474trl c2474trr (by decide +kernel) c2474trl_closed c2474trr_closed
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 406182981) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 14118631497
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c20cf83fe03c4cf100c3c3003f0ccd
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 14134631497
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13ffc000fc033f0fcf0000c0f0303c3c0f3f0
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03cf8303f0ccfc03c20c33433cd0ff34033e
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 14144239497
noncomputable def c2477tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x8e90039d727a400e75c8e16eb6d4238435db509e10d76d42785badb500065db8d3064400d738a5f0035ce27240003000000000c00b240003000060032c5001ab6e34c
noncomputable def c2477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x5db4cc4002b6d33118b00338967a6b6e7ac000003140699c00ce259e95db9eb0031badb708e95db9eb0696b6eb601a55dbad8297eb6eb6000c0d76dc23a6b6e7ac
noncomputable def c2477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178198604640) c2477tll c2477tlr
noncomputable def c2477trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xa67000243c001770c1b0006d31808019badc950000c5180862c00090f1a3adb621468d76d885a675db62163a5bad47d8e90d751f67a435d47d9e96eb51f699eb6d885
noncomputable def c2477trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x1a3ad4869e99eb521a71a35d4869e3a5b61f9f9e96d87e7e99d7521a78e90ce7e7e99dbae96f0066d8963e99c35e96f0060ce44bc68c35e96f1a36eba5be7a4339f9f
noncomputable def c2477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 45550619) c2477trl c2477trr
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 406182981) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x6ebadb5db0d7003000), (unpackWindows 7 2 6 0x9e98e9a671a318b006000), c2477t⟩
theorem c2477tll_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tll.values = true := by
  decide +kernel
theorem c2477tlr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tlr.values = true := by
  decide +kernel
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178198604640) c2477tll c2477tlr (by decide +kernel) c2477tll_closed c2477tlr_closed
theorem c2477trl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477trl.values = true := by
  decide +kernel
theorem c2477trr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477trr.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 45550619) c2477trl c2477trr (by decide +kernel) c2477trl_closed c2477trr_closed
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 406182981) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 14272239497
noncomputable def c2478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f003cf0f00fcf3c0ff000c3c3033c3ff0
noncomputable def c2478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc3c4ccdcff3ffc03c7ccd
noncomputable def c2478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2478tll c2478tlr
noncomputable def c2478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc03f00c303cf08fc2030b0c20f0bfc2
noncomputable def c2478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffccfcf3f30ffc3f0cfff3f
noncomputable def c2478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2478trl c2478trr
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2478t⟩
theorem c2478tll_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tll.values = true := by
  decide +kernel
theorem c2478tlr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tlr.values = true := by
  decide +kernel
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2478tll c2478tlr (by decide +kernel) c2478tll_closed c2478tlr_closed
theorem c2478trl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478trl.values = true := by
  decide +kernel
theorem c2478trr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478trr.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2478trl c2478trr (by decide +kernel) c2478trl_closed c2478trr_closed
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 14464239497
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f133343fcfcf00fcf3f3ffc
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30fc033f37fcd0f08303
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 14528239497
noncomputable def c2480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cfcf003c3fc3ff0f0f3f3033c3c3000c0c303cc3cf0
noncomputable def c2480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340cdf03430d3c340f10037ffcf3f03fc00c4c0d
noncomputable def c2480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2480tll c2480tlr
noncomputable def c2480trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03330c303300fc033c0c0c20f08fcdf3343cdff34003
noncomputable def c2480trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc03f3f0ffc330fcf3f
noncomputable def c2480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2480trl c2480trr
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480tll_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tll.values = true := by
  decide +kernel
theorem c2480tlr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tlr.values = true := by
  decide +kernel
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2480tll c2480tlr (by decide +kernel) c2480tll_closed c2480tlr_closed
theorem c2480trl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480trl.values = true := by
  decide +kernel
theorem c2480trr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480trr.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2480trl c2480trr (by decide +kernel) c2480trl_closed c2480trr_closed
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 14592239497
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f000f10ffc0fff0003f03cf00cfc00f30000c0f0300c3c0f3f0
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0f030c0fc033f0ff340c020c33403cd03f3403c2
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 14912239497
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cdf0f3730cd003c430cd00f3400fc303f030f0000c0f030cc3c3c0fc
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cff303fffccc303f00cfc3f33cfccff3c20cf08f3c203cccff33
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 15104239497
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00f10fc43fc03f0cfcf3f0ffc
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3cc3c20f34fcdff37c33
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 15168239497
noncomputable def c2484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c2484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337ffc03f3cfc0ff00f1
noncomputable def c2484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2484tll c2484tlr
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3ff3cfff30ccffcd0f0bc33fccfc3f
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2484t⟩
theorem c2484tll_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tll.values = true := by
  decide +kernel
theorem c2484tlr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tlr.values = true := by
  decide +kernel
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2484tll c2484tlr (by decide +kernel) c2484tll_closed c2484tlr_closed
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 14272255497
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fffc2f00f3c2c0083c23f08cfd03c70f103f0030f0c3c3cc3f3cfd
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 14086663497
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303df0f40f1c3c403dc3f0c3100c3c3003f3c31
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0ce333bcce3f0bfc2f3f43c2cf080ce
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 14089863497
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f70fc00c3c3003f3c31
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc038ccef338fc200083c2cf0bfc2
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 14093063497
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d03f30fc00c0c30f0c3c31
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcccef33b03fcf08fc233f7cfd0f0bfc2
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 14105863497
noncomputable def c2489tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff303c3c0fc30000c0f030030c0f330
noncomputable def c2489tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f331ffcc7f0313ffc000fc033f3fc31
noncomputable def c2489tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2489tlll c2489tllr
noncomputable def c2489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3f7f0fd0f3f430fd3fcf7ff3d3c3f4f33d3f0f7fc3d3c0f7fcf1fcfc7fff1fc0f7f33d
noncomputable def c2489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2489tll c2489tlr
noncomputable def c2489trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0bfffd000083ffd0cff4f3fdfcff4fffd
noncomputable def c2489trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc38fc0eff0380c0e0c038f00efc0383c0e
noncomputable def c2489trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2489trll c2489trlr
noncomputable def c2489trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c3f0ccffffcefcf38ffce0c0fffccefc338fcceffc3bf30e0fc38ff0e3c338f3ce
noncomputable def c2489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c2489trl c2489trr
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2489t⟩
theorem c2489tlll_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tlll.values = true := by
  decide +kernel
theorem c2489tllr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tllr.values = true := by
  decide +kernel
theorem c2489tll_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2489tlll c2489tllr (by decide +kernel) c2489tlll_closed c2489tllr_closed
theorem c2489tlr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tlr.values = true := by
  decide +kernel
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2489tll c2489tlr (by decide +kernel) c2489tll_closed c2489tlr_closed
theorem c2489trll_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trll.values = true := by
  decide +kernel
theorem c2489trlr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trlr.values = true := by
  decide +kernel
theorem c2489trl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2489trll c2489trlr (by decide +kernel) c2489trll_closed c2489trlr_closed
theorem c2489trr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trr.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c2489trl c2489trr (by decide +kernel) c2489trl_closed c2489trr_closed
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 14109063497
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfdf3c00fc00c3c3033c3c31
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30fc33f3cfccce3ff7ffd0f0bcce
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 14118663497
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8c3ff3f43c233f80f1f0f40fc00c3c30f0c4cfd
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 14121863497
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c7c3d03f3c3100c3030f0c00f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 14125063497
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfef3f43c2f3f80f1f0f40fc00c3c30f0c4cfd
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 14134663497
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33fbcfefff43fd3ff43c233f40f1f0f40fc00c3c30f0c7cfd
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 14137863497
noncomputable def c2495tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x29d6f6ed297cf5bdbb4002936f6ed297ccdbdbb4cdf336f6ed000a1673bb4a5f259ceed3378800018000000000600cf58000180000c000de5337c9673bb4
noncomputable def c2495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x139b6868cfd80059a6019e000f6b6f9b8003dc500000194c08000000328133f60001235fb48000281a5f20016f3337c8005bccbed20000a0737d800048d
noncomputable def c2495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538236988340) c2495tll c2495tlr
noncomputable def c2495trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x52f39b7b9af9bce6dee60029d6f5b7a97cf5bd6decdf3d6f5b7800a4dbd6dea5f336f5b7a97c96736de000c59cdaf800037ada52cdf259cdb7b37ccdbd6de
noncomputable def c2495trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14bb7adcf7be6edeb73def9b80b3ccf052f39b73def9bce6dcf7019e000163ef9b8000897be6edeb7b9806780b39eebe6e02ce7b814b80b3ccf
noncomputable def c2495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89044737766) c2495trl c2495trr
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538381986214) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x75bd9b7a59cc059b7ad9cda00140018000), (unpackWindows 10 3 5 0x337d99fbcdf34be6f9b82970028033c0030000), c2495t⟩
theorem c2495tll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tll.values = true := by
  decide +kernel
theorem c2495tlr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlr.values = true := by
  decide +kernel
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538236988340) c2495tll c2495tlr (by decide +kernel) c2495tll_closed c2495tlr_closed
theorem c2495trl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trl.values = true := by
  decide +kernel
theorem c2495trr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trr.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89044737766) c2495trl c2495trr (by decide +kernel) c2495trl_closed c2495trr_closed
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538381986214) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 14141063497
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c3003f3cfc
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f0f08cfef3fbc3f
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 14083471497
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf103f30fc00c3030f0c00f1
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff3ce3f3bfceff0bc0e0f0b3c23f083ce
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 14089871497
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fff0bc0ecf0b0020f08fc233f40f1c3c40fc00c3c30c3f3cfd
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 14102671497
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d33cf4f0f10c0f7303d003f0c0fc000c3c0303c0c000f1
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc33ceccf38303f0cf0b33c2cc3f4f00200f08f00e
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 14105871497
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e30fc3c20038c0e03c4cfd00c3c3003f0002
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 14109071497
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f0380f100c3c3003f0cfd
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 14115471497
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3f43c2f0f80f100c3c3003f0cfd
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 14118671497
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c7c3d03f3c3100c3030f0c00f1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 14121871497
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f40fc00c3030f0c00f1
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe0f0bc3e33f83fe
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 14131471497
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f43c2f0fbcfc03c40fc00c3c3033f0cfd
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 14134671497
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f0f80f100c3c3003f0cfd
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 14080279497
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43c230fc0f100c3c3003f0cfd
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 14208295497
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c7ffccff0ffcc0c40fcc3f303c00c3c30f0f03fc
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300fc0330ff3c23f0bcc2f3f4cc20f0bfc2
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 14272295497
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccffcf08fc2f3f70020f0bfc2
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 14336295497
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff003f00cc3f3f0bfc2f3f43c2cf08003
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 14464295497
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33fc3c233f7cfdf00fffc0ff0ffcf0f0030f0c0c3c03f00f1
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 14528295497
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3c2f0f4cfdf3f7c03
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 14656295497
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc03f3f43c230fc0f13ff3ffc03f0030f0c3c3c0ff0cfd
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 14784295497
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 14976295497
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 15104295497
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c3c30f0f0cfc
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3333f7cfd0f08c3f
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 15168295497
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 15296295497
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 14080303497
noncomputable def c2519tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8be23aadf50cd880037d48be2000df50cd88eab7d4000c000da500030eab6cc00000000600cd480001808bd200006000032eab6cc
noncomputable def c2519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x355755b56c5e000ea95f178003aa5000c01d56d40002eab9998be2baadf50000000328100003aae6640668003aa5
noncomputable def c2519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882798933972) c2519tll c2519tlr
noncomputable def c2519trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194c08066aeabac56c5ebaaeb15f17aeabac5019a3aaeb15b178eabac58be201d56f4cd8d5755bd8be355d56f5f178eabac5
noncomputable def c2519trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f17d5758af7c5e01d62bc066d5758af6c5f55d62bc06680758af019a000123db17800048f7c5e000123db1780758af
noncomputable def c2519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89600770) c2519trl c2519trr
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882750477757) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 7 3 5 0x117c4cd8be2f6c5e03340030000), c2519t⟩
theorem c2519tll_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tll.values = true := by
  decide +kernel
theorem c2519tlr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tlr.values = true := by
  decide +kernel
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882798933972) c2519tll c2519tlr (by decide +kernel) c2519tll_closed c2519tlr_closed
theorem c2519trl_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519trl.values = true := by
  decide +kernel
theorem c2519trr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519trr.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89600770) c2519trl c2519trr (by decide +kernel) c2519trl_closed c2519trr_closed
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882750477757) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 14083511497
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c20f380f100c3c3003f0cfd
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 14086711497
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43c20f380f100c3c3003f00fd
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 14089911497
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30fc3c200380ce03c4cfd00c3c3003f0002
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 14099511497
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0fce0c0fc03c20c3f43ffd00f3800f1003f00cfc3cfc000303c0c00f303ffc00cf1
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 14105911497
noncomputable def c2524tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4bd37562aa00095d58aa84bd38adeaa12f4deb7aa800257adeaa000962b7aa84bd2aadeaa12f48077aa8002401deaa12f4800018000000000600cd48000180000c000da500092ab7aa8
noncomputable def c2524tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f48ef57dc33535bd5f712f4e1557dc4bd37555f70cd4e1557dc33523bd5f70cd480037dc4bd2000df7000356f56c400258562aa00030ef56c4000cac55b10cd4dd557dc
noncomputable def c2524tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302685125288) c2524tlll c2524tllr
noncomputable def c2524tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19b7556e95a97dd55ba56a5e000ee940000003281019a000ee95e978003ba53352ac2ab80cd4d6eaae04bd35baab80cd48eeaae03352ac55f712f4ab157dc4bd23baab812f4ab0aae0
noncomputable def c2524tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b158c900000194c080000ef58c96a5eac56e95e97ab15ba500015bd6325e978ef5ba56a5f5bd6e95e97e155ba5019b8556e95a97e155ba56a5e3bd6e95e97d6f5ba5
noncomputable def c2524tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102350142373) c2524tlrl c2524tlrr
noncomputable def c2524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302674233308) c2524tll c2524tlr
noncomputable def c2524trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7a5eac2b0980030077536019aac2b099a97d6eac267a5f5bab099a97ab0ac267a5e3bab0980668eeac266a5e3bab09800056ea91a00018ac4c080000eea91a0000ac2a468066d6eac26
noncomputable def c2524trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f4dd5853e335385614f92f4e2b753e4bd37add4f8cd4e2b753e335375614f8cd4aab753e4bd2aadd4f8cd4807753e000d75614d800361585364bd201dd4f8cd4deb753e
noncomputable def c2524trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 850097462) c2524trll c2524trlr
noncomputable def c2524trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e9780774d7019aaadd35c06680774d76a5eac2935de97ab0a4d76a5e01dd35de978eea4d76a5f5ba935de97800048f019a000123da97800048f6a5e3ba935de97d6ea4d7
noncomputable def c2524trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a97e1584d77a5f856135de97dd584d7019b756135da97dd584d7019b856135c066e2b74d76a5f8add35da97deb74d77a5eaadd35c066deb74d77a5f7add35de97e2b74d7
noncomputable def c2524trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1827419157719) c2524trrl c2524trrr
noncomputable def c2524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302685123902) c2524trl c2524trr
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99291906) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc2b1756315bdeb7556e01dd58ad6f51deb8556eaaab0aadd43ba80018000), (unpackWindows 7 3 5 0xf4bda9780cd4bd266a40030000), c2524t⟩
theorem c2524tlll_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlll.values = true := by
  decide +kernel
theorem c2524tllr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tllr.values = true := by
  decide +kernel
theorem c2524tll_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302685125288) c2524tlll c2524tllr (by decide +kernel) c2524tlll_closed c2524tllr_closed
theorem c2524tlrl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlrl.values = true := by
  decide +kernel
theorem c2524tlrr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlrr.values = true := by
  decide +kernel
theorem c2524tlr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102350142373) c2524tlrl c2524tlrr (by decide +kernel) c2524tlrl_closed c2524tlrr_closed
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302674233308) c2524tll c2524tlr (by decide +kernel) c2524tll_closed c2524tlr_closed
theorem c2524trll_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trll.values = true := by
  decide +kernel
theorem c2524trlr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trlr.values = true := by
  decide +kernel
theorem c2524trl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 850097462) c2524trll c2524trlr (by decide +kernel) c2524trll_closed c2524trlr_closed
theorem c2524trrl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trrl.values = true := by
  decide +kernel
theorem c2524trrr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trrr.values = true := by
  decide +kernel
theorem c2524trr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1827419157719) c2524trrl c2524trrr (by decide +kernel) c2524trrl_closed c2524trrr_closed
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302685123902) c2524trl c2524trr (by decide +kernel) c2524trl_closed c2524trr_closed
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99291906) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 14115511497
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f3ff83c20ffbffe33f7cfc03c40fc00c3c3033f3cfd
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 14118711497
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c20ff80f100c3c3003f0cfd
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 14121911497
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f40fc00c3030f0c00f1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe0f0bc3e33f83fe
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 14134711497
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9be63aadf50cd980037d49be6000df50cd98eab7d4000c000da500030eab6c400000000600cd480001809bd200006000032eab6c4
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b378eabacd6cde000ea95f378003aa5019a3aaeb340002eab8999be6baadf50000000328100003aae2640668003aa5
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883067369428) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x336755d56f800355755b6336601d56fa6f980755be00000194c080005571302019abaaeb35b37aeabacd7cdebaaeb3400300755b6
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f37d5759af7cde01d66bc066d5759af6cdf55d66bc06680759af019a000123db37800048f7cde000123db3780759af
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678404371902) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145217329869) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 7 3 5 0x137cccd9be6f6cde03340030000), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883067369428) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678404371902) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145217329869) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 14080319497
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc3c230fc3ff33f7cfc03c40fc00c3c3033f3cfd
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 15427367497
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c40fc00c3030c0f30fc
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff3ce300ccce0f0b3c23f083ce
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 15491367497
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3338c03cf08cc20f08fc203c7031f0c40fc00c303cc3f30f1
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 15555367497
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f3f083c2cf08ccec3c7c3103c40fc00c303cc3f3002
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 15619367497
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00cc03333b3c23f08003c3c7c3103c40fc00c303cc3f03c2
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 15747367497
noncomputable def c2534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f3f083c2cf08cce03c70fcf0c703c00c003c03f30f1
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2534t⟩
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  decide +kernel
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 15875367497
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3338c03003b3c23f0b00ec3c7c3103c40fc00c303cc3f03c2
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 15939367497
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c40fc00c003cc0f30fc
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c03fc0ff0cecf08fc20338cce
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 16131367497
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fcfc20f0b3c2333bc3103c40fc00c303cc3f30f1
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 16195367497
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0080f1c3c4cf103f30fc00c3030c0f3c31
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330ff3ce3f3bfce333bccecf08fc2ff083ce
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 16259367497
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cccce3f0bfc2f3383c203c70f1c3f0030c0f00fcf0c73c2
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 16387367497
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fcfc20f0b3c2333bc3103c40fc00c303cc3f30f1
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 16515367497
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fccce30cc0cecf08fc2c33b0f1f0c40f103f003000f303cc3f03c2
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 15366575497
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338c3f0f0b3c23f080f1c3c70fc00c00fcf0c700d
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 15366591497
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30ff3c200083c23f080f1c3c70fc00c00fcf0c700d
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 15366615497
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3000c0c300cc00fc
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfce30fc3c2cc340cdc334cce
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 15366663497
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce3338fc20f0b3c2033803d03c70f130c403003f30fcf0c703d
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 15366695497
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc703df0c4ffcfff00f1f3f00fc33f3cf000c0cf00fc03fc
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3c23338ffdf3f43fdfff7cce
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 15366703497
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f1c0f7c3df0c40f100c00fc0ff0cf1
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ce30fccfffff43c2f3f43fd3ff4cce
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 15369767497
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30fcfc20f0b3c2c0380f1c3c70fc00c00fcf0c4002
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 15372967497
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03fc0ff0ce3f080ce33383c203c70f130c403003f30fcf0c73c2
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 15763367497
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08cce330fc3100c033c03f00f1
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 15891367497
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff13f3c4f3f1003c4f3313fcc4f0f13c0c400fc033f0033c000c00c3003cf0fc31
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f0c0fc33c30ff0c3c3f0c30c33ce0ff3830ce00c380f0e0f3383cc3
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 15955367497
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc43ff10f3c430f1033c433f13c0c400fc033f0033c000c00f3003cf000f1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc303f0cf0c3fc300cfc3fce0c30c03ce00f0830ce03f383cc3
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 16211367497
noncomputable def c2553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c00cf0333c3ccf0f03c000c3c0300c0f3f03c
noncomputable def c2553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c400f13c3c400fc0fcf0ff3cffcf0f031
noncomputable def c2553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2553tll c2553tlr
noncomputable def c2553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cefc33833ce3cf3830ce00f08f00efc038f0ce
noncomputable def c2553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf3f3fcfcff0f3fc0cc30f33c3cc33f3
noncomputable def c2553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2553trl c2553trr
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2553t⟩
theorem c2553tll_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tll.values = true := by
  decide +kernel
theorem c2553tlr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tlr.values = true := by
  decide +kernel
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2553tll c2553tlr (by decide +kernel) c2553tll_closed c2553tlr_closed
theorem c2553trl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trl.values = true := by
  decide +kernel
theorem c2553trr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trr.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2553trl c2553trr (by decide +kernel) c2553trl_closed c2553trr_closed
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 16275367497
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33ccccef33bcf303c40fcf0c4f3c00c033cfcf03c2
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 16531367497
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f13ffc4f031003c40cf103cf000fc000c00f3000cf00cfc
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc33f30ffcc303f0ff3830f30c33803ce03f383cf3
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 15382583497
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233380f100c00fcf0c430d
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 15382615497
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13fcc400f13c3c4f0313f0c400fc000c00c30033f0f331
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc3fce0c0fc3c3f0c3383cce00c340f0d00f0833ce
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 15382631497
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430df3c7ff10037c31fcc40fc00c03300ff00f1
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3f38c3f3cfcc0e3c38002f337fcd0f08cce
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 15382655497
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df3f3c3103c40fc00c0cf0f3c0cfc
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30ffffdfcf43fd3ff43c2
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2560M : Machine 4 := unpackMachine4 15382695497
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf7ff1f0f7cf1fcc40f10fc7ffc0ff0ffc33f003003c00fcf3f3c31
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33fffcef338fce0f0bf3df3f7ffd3338c3f
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 15382703497
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf7f3d0fc7ff1f0f7f3103c43fc00c00fcf0c7cf1
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfce30fcf3ffff43c2f3f43fd3ff4cce
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 15385767497
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf13cfc400f13c3c40cf1003f00cfc000c0033003cc0f031
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3fce0c0fc333f03c3830ce0300803c200c3833ce
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 15580967497
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f00cfc30ce00f380f03003c430f1000c000fc3c0c403c2
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 15772967497
noncomputable def c2564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f10ffc43cf1003c430f10cfc4f0313f0c400fc000c00c30033f0ff31
noncomputable def c2564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0c0fc3c3f00cfc0fce0ff383cce00f0830ce00f380f03
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2564t⟩
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tl.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tr.values = true := by
  decide +kernel
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 15900967497
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc43ff1033c43cf10cfc4f031003c400fc000c00f30033f030f1
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0f030c0fc033f00f380fce0300803c20c3383fce
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 15964967497
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff13ffc433f10c3c43cf13cfc4fc313fcc40cfc000c000fc3c0c400f1
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc3c3f03c0c303f00cfc3fce0000c03ce0c3383cce03f380c03
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 16156967497
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc033f03f3830ce00f380f330ffc430f10cfc4f031000c000fc003c403c2
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 16220967497
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c20c33833c2cc3c403c23cf08f031003c4c0fc000c000fcf03f030f1
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cff303fffccc303f00cfc3f33cfccfc3ce00f38c3ce03cccff33
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 16476967497
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f10ffc40cf10f3c433f13c0c400f1000c000fc033f030f1
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f00cfc0f3f03f383fce00f0830ce00f380f33
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 16540967497
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc3ff30c0fc0f3300f380fce0cfcc03c20c3c40cc23c0c4003003cf000fc003c430ce
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 16604967497
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc403c20cfc4f3f10ffc400f10c3c40cfc000c000fc3c0c43cf1
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0ff30c0fc033f03ccc0cf300f380fce0ff3803f3
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 15459367497
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3f3c3103c40fc00c3030f0f0cfc
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc0330fc3fe0f08cfef3f8ffe
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 15523367497
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bc3103c70f103f30fc00c303cf0f3031
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3f8c03f00ffc20f0b3c23f08cfe
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 15587367497
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffcfef00ffc2cf08fc233fb00203c70f1c3f0030f0f00fcf0c43c2
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 15651367497
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f1c3c70fc00c3c3c03f3c31
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00fcfe3f0bfc233f8003
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 15779367497
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc3c233fbcfe03f3c3100c0c3cf0f00f1
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 15971367497
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc03f0c40f100c3c3c03f03c2
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 16163367497
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 16227367497
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf103f0cfc00c3030f0f3cfc
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc3330fc3fe0f08cfef3f8ffe
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 16291367497
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 16419367497
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe0f08cfef0cfcfcf0c40fc00c3c3c33f00f1
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 16547367497
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 15398591497
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33fbcfe3f083c2cf0bfc2f0340f1c3c70fc00c00fcf0c7002
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 15398631497
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08c3e33f80f100c00fcf0c7c0d
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 15398639497
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c7c0d
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 15398663497
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08cfef3f80f100c00fcf0c7c3d
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 15398671497
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003f00f1
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 15398695497
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0f08cfef3fbc3103c4cfc00c00fcf3f3c3d
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 15398703497
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c00fc0ff00f1
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3c20ff4ffdfff4cfe
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 15398711497
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c7c3d
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 15398719497
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f08cfe30fc0f100c00fcf0c7c3d
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 15401767497
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcffefffbcfef0f8cfe0ffbc0233c7cf1f0c4030c0c00fc03c43c2
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 15404967497
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0f100c00fcf0c43c2
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 15411391497
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ffcf0c40f10ff33fc00c00fcc3f0ffc
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcfe30fccff3f0bfc2c0083c2cf08cfe
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 15411431497
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc3c230f8cfef0c40f100c00fc0ff3c0d
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 15411439497
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3c233f8c3ff0c40f100c00fc0ff3c0d
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 15411463497
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f83c233f8c3f03c7ffcf0c43fc00c00fc3ff3c3d
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 15411471497
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3df3c43f103c7ffcf0c4cf10ff0cfcf3f03f000c303003f0ffc
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffe30fccff0ff8cfef3f83c2fff7c02f0f8ffe
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 15411495497
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c00fc33f03fc
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfef0f43c233f8c3f
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 15411503497
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c00fc0ff00f1
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3c20ff4ffdfff4cfe
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 15411511497
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3c233f8c3ff0c40f100c00fc0ff3c3d
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 15411519497
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3c233f8c3ff0c40f100c00fc0ff3c3d
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 15414575497
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c43cd
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 15414591497
noncomputable def c2604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c43fc00c00fcc3f33fc
noncomputable def c2604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f37ff10fc73f13fc7c0d
noncomputable def c2604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2604tll c2604tlr
noncomputable def c2604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feff0b03e03fb3c2ff370020f08fc2
noncomputable def c2604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffef3f83fecffbffe
noncomputable def c2604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2604trl c2604trr
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2604t⟩
theorem c2604tll_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tll.values = true := by
  decide +kernel
theorem c2604tlr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tlr.values = true := by
  decide +kernel
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2604tll c2604tlr (by decide +kernel) c2604tll_closed c2604tlr_closed
theorem c2604trl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604trl.values = true := by
  decide +kernel
theorem c2604trr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604trr.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2604trl c2604trr (by decide +kernel) c2604trl_closed c2604trr_closed
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 15414615497
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3ffe0c0fc03c200f340fcd0c3f8f3f1003c40cf1033f0003003cc000fc3c0c4fff1
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 15414631497
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0dfc343f103c7cf1ffc43fcf0c43f000c00f003f3f31
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f33f8ffe3cfc3c230fbfcdf3343cd0c08f3e
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 15414655497
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33fbffd0f0bcfe0ff7c3103c4cfc00c00fcf3f0ffd
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 15414663497
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8c3f0f08ffdfff4cfef3f7c3d33f7c3100c00fc03c43fd
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 15414671497
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c43fd
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 15414695497
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dfff3c3103c7cfc0ff00fc00c03f033f0ffc
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fccfef3fbffd0ff4ffd0f08c3f
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 15414703497
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c00fc0ff00f1
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3c20ff4ffdfff4cfe
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 15414711497
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff33fbffd0f08ffef3f40f1f0f43fc00c00fcf0c43fd
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 15417791497
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00df0008f031003c7c0f1f03f003fc000c30030003f3c3fc
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffcc3ffc3fe0c0ff303f0c3fb30fe3cf080fc23ff0803fe
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 15417831497
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0df337cf1ffc7c0df0c7f3100c00fc0ff00f1
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe30fcf3f03f8cfe0f08c3e3cf83fe
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 15417839497
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c7ff1f037c3100c00fc0ff00f1
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcffe0f08cfe0ff8c3f
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 15417863497
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7c3df3f7c3100c00fc0ff00f1
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffe33fbcfe0ffbffe
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 15417871497
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdfff4cf1f3c7c3d0ff3c3100c303003f00f1
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe30fccfff3f83fe0f0bc3e33f8ffe
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 15417895497
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7ffdf0c40f1f0f43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ff8c3f
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 15417903497
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c00fc0ff00f1
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fccfe3ff7ffd0f083fe
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 15417911497
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff83c233f8ffef3f40f1f0f43fc00c00fcf0c7ffd
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 15417919497
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff83c233f8c3ff3f40f1f0f43fc00c00fcf0c7ffd
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 15421063497
noncomputable def c2622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fccfef3f83fff3f7c3d33f7c3100c00fc03c43c2
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  decide +kernel
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 15421071497
noncomputable def c2623tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d3c3c7f0f13c0f4f031000c3c030003f000f1
noncomputable def c2623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fbf00200f08f3fd3c3f7f0fd0cff7f3fd
noncomputable def c2623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2623tll c2623tlr
noncomputable def c2623trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffcff8303f0c3fc33fe0c3f8f0fefc3f8f3fe
noncomputable def c2623trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c2623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c2623trl c2623trr
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2623t⟩
theorem c2623tll_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tll.values = true := by
  decide +kernel
theorem c2623tlr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tlr.values = true := by
  decide +kernel
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2623tll c2623tlr (by decide +kernel) c2623tll_closed c2623tlr_closed
theorem c2623trl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trl.values = true := by
  decide +kernel
theorem c2623trr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trr.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c2623trl c2623trr (by decide +kernel) c2623trl_closed c2623trr_closed
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 15421079497
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30fc3ff0f08cfdf3f7c3100c00fc03c4cfe
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 15421095497
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7ffcf0c40f1f3f03fc00c00fc33f0ffc
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f0f08cfef3f8cff
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 15421103497
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c00fc0ff00f1
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffccfe3ff7ffd0f08c3f
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 15421119497
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f08cfe30fc0f100c00fcf0c4cfd
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16643367497
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c4cf1f3c70fc00c303003f00f1
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfceff383cecf08fc2ff0b3ce
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16646599497
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3008cf1f3c40cdc3f00f100c303003f30f1
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcfceff3803fff083ce0f0b3c23f0b3ce
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16646631497
noncomputable def c2630tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x18056b58dc000da00075ac80031a002b5ac80001800eb58dcc45ba00000aa001a3a00003ac80000000000180345a60000018000006000038940623a00015ac8
noncomputable def c2630tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd100075be9000ce0007595d0030e002b595d0622d00015be901a3c0000395dc45aa0000040d01a2d00003b99c45aa000004550623c0001595d
noncomputable def c2630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c2630tll c2630tlr
noncomputable def c2630trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x18056b2d3a000d100077e3600311002b7e360000600eb2d3a0000000065302000001d6b7c1a0000600eb5be900018056b5be901a2d000003020622d00008d2a
noncomputable def c2630trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x311002b56d700311002b2d72000d10000068f00311000756d700000ad6b7c6200018056b77460622d000035560622d00015556000d100072d72
noncomputable def c2630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25785235270) c2630trl c2630trr
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3371552168937) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x56b500eb5002b500075000150000300000), (unpackWindows 7 4 5 0x1800311000d10622d01a2d0000600000), c2630t⟩
theorem c2630tll_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tll.values = true := by
  decide +kernel
theorem c2630tlr_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tlr.values = true := by
  decide +kernel
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c2630tll c2630tlr (by decide +kernel) c2630tll_closed c2630tlr_closed
theorem c2630trl_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630trl.values = true := by
  decide +kernel
theorem c2630trr_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630trr.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25785235270) c2630trl c2630trr (by decide +kernel) c2630trl_closed c2630trr_closed
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3371552168937) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16646663497
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fd00f4cf1f3c703d03c4c31f0c40fc00c3030c3f30f1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c3fcf3bcce0f38fcec33bfc2033b3c2f0083c23f08cce
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 16646679497
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdc3f00f100c303003f30f1
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcf38fceff3bfc20f0b3c23f083ce
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 16646695497
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x193549863351933400037c64f6ca00355725000000003140464cd0d5261600064c00d586400000851745010001978633cf0000056145d1818f6c355784a000060000d3140000000000c013346000003000001a145d4c5000062618cf4c
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x18f55785b8f0064d585135dc018f54985b8f18f6c35572a1864cd0d58584618f6c35492a18019300000d0f000011745180864cd000006020000000c5180864e40000d57d3db2800d55d74018f5578636d4cd6000d5261401930037e436
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 25993695565) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x55784356154986145d0d55c00d55614435490000c0000), (unpackWindows 6 3 6 0x18f6c01930063c64cd000180000), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 25993695565) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 16646703497
noncomputable def c2634tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7de8000269400000032817de80001234cf58003c99003438c5fd000d26317f400000000601eb30000180000c000de5000d4e317f4
noncomputable def c2634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x69809c63d74ff00098f5019801c63d41a601318f5d3ee0027b474fb8013ed1003498c7ac400d4e31eb17de80002734cff00038e5
noncomputable def c2634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820190897) c2634tll c2634tlr
noncomputable def c2634trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3538f58f80678079f2e000c38f58f800d263d63e33d60000c080000065302019e01c7be41a78131ef9069e09c7be4000463dd1a
noncomputable def c2634trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a78271bc7019e000163c1a78071bc7069e04c6f1c1a7827df5ed3ee002691b4fb8013a46069e04f7d78000463dd6a
noncomputable def c2634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3640924322374) c2634trl c2634trr
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3641863911669) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x982719c6298c4718813100e200240018000), (unpackWindows 7 3 5 0x6b4fb834f019e67ac0030000), c2634t⟩
theorem c2634tll_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tll.values = true := by
  decide +kernel
theorem c2634tlr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tlr.values = true := by
  decide +kernel
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820190897) c2634tll c2634tlr (by decide +kernel) c2634tll_closed c2634tlr_closed
theorem c2634trl_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634trl.values = true := by
  decide +kernel
theorem c2634trr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634trr.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3640924322374) c2634trl c2634trr (by decide +kernel) c2634trl_closed c2634trr_closed
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3641863911669) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 16646711497
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdc3f00f100c303003f30f1
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcf38fceff3bfc20f0b3c23f083ce
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 16649767497
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f08cf1f3c4002c3f00f100c303003f30f1
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff3ce3f3bfce033b0ce3f0bfc200383ce
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 16780967497
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c2f0080c233c40f1c3c7cf100c40fcc3f003c00c3030c0f3031
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc00cfceff38c030f3bfc2303b3c2f3083c23f0b3ce
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 17100967497
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20f0b3c23008cf1f3c7c0203c4c31f0c40fc00c3030c3f30f1
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ff00fffcec00f03fcf3bcce0f3b0ce30380ce3338fce
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 17420967497
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf08c0233c7cf1f008c3103c40fc00c3030c3f30f1
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fff3b03330fc3cecf380ceff08c0ec338fce
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 17740967497
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08cf1f3c7c02c3f00f100c303003f30f1
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03330fc0ffcf38fceff08c0e0f3bfce
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 16723367497
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ff33c30c0ff33ce00f0833ce0cf0cf0f1303f000f133cf00030f00c00f3c003f0f002
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 16915367497
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00200f0b00f1c03f000f13c3c70f3c33cf0c03c000c3c03003cf000fc
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fcc0ffcc00c33c3ccf0c0003c000c33ce30f0b300eccf38c003
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 17043367497
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30c0fcf00200f0833ce003f000f1000c3c03003cf0f0f1
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 17171367497
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf4800399933d239e674400000032817a6801cf361e9a4f33cd800016644a040004ecc898000c39e96f0003000379400000000601e930000180000d6645e50003667a5bc
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x658073b6b01973ccedac067800048f33d239da8c8cf4e676a32019f3b3131c067cf33d26000c39d98b8000322530233d20000c080000065302019e01cf498003667662e
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890373642705) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x333c8e79ccec39da7998073b3233b300018000), (unpackWindows 4 3 5 0x19e67a40030000), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890373642705) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 17235367497
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0800f13c3c4f00233cf000fc000c3c03003cf0c0fc
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f0c0ff303f03cfc33c3ccf0833ceccf3b33c3
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 17363367497
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c400fc3c3f3f0fc0fcf0ff3c000c3c03003cf3ff3c
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ffc0fc33f33cfcff3f30cf38f3ce3c00bf00200f0bf3ce
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 17491367497
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1003c4f0f1ffcf03f3c3fcf000fcfccf0333c3ccf0f03c000c3c030fc0f00f3c
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f3cfcff3f3fc3cff0333c3cc33f33cf3bf0ce0cf3bf00efc00803c23c33bf3ce
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 17555367497
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f1ffcf000fc003c40f3c0fcf0f03c000c3c030fc0f0ff3c
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff3cfcff3f30c0fff3cefc0cc33ce00f0bf00e3cf3833f3
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 17683367497
noncomputable def c2649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3cffcf3f33c03cf03f3cfc0f0333c000c3c0303c0f0f33c
noncomputable def c2649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c43ffc3fff3fffc3cff3f3fc3c3f3f0fc0cff00ffc
noncomputable def c2649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2649tll c2649tlr
noncomputable def c2649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0333c3cc33ce3cf3bf3cefc038f0ce3c00bf00200f0bf0ce
noncomputable def c2649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3ff0c0fff03f0cfccf3f3fcfccf0ff
noncomputable def c2649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2649trl c2649trr
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2649t⟩
theorem c2649tll_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tll.values = true := by
  decide +kernel
theorem c2649tlr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tlr.values = true := by
  decide +kernel
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2649tll c2649tlr (by decide +kernel) c2649tll_closed c2649tlr_closed
theorem c2649trl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649trl.values = true := by
  decide +kernel
theorem c2649trr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649trr.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2649trl c2649trr (by decide +kernel) c2649trl_closed c2649trr_closed
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 17875367497
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc0fff00f0833ce0cfcc00f13c3c40f3c000c3c030003f0f002
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 16662591497
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcf00200f0833ce003c4f0f1000c3c030003f00f0d
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 16662615497
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd48003999000c39d94d5a974eb3ad80000000ca040005951281000d6545a500004eca89800000000601a930000180000c000da51a970073ad8
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66800048f019b3b2931c066ceb3b26335239d9ca8cd4d67672a00000194c080002a25302335239d66e4cd4d6759b933520000c080668073b26
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895968565) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b3b0e76acea39d67598073b2a33b280018000), (unpackWindows 4 3 5 0x19a66a40030000), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895968565) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 16662631497
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4fcf1f33f000f13c3c400fcf03f00f30000c3c030f3cc00cfc
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff3f3fccf38303fcc0fc03c23cf080c02f3c34f0023f00833ce
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 16662671497
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ff33ce0c0ff33c200f0833c20cf38cf3d3c3c40f3d303f00030f00c000fc003c4f002
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 16662695497
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd9bf9ab40030efe6bd33d2000ee6400000032810001e6d4a04067dfd0ea55cf401df3e00005fcda98000de8756f0003000379400000000601e930000180000de6d5e5173d5f37cf8
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x67dfcd4d701977f427dc065df37f4e32e63bfb508cb9e6fed42019e000123c0678077f2633d23bfa0d8000006530232e79be6fa4cf480003020000da94c08cf4e6fe836
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874444200937) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19bf877f66f91df37cdc03bf9b5bfa17f340018000), (unpackWindows 6 3 5 0xcb980cf019667a40030000), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874444200937) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 16662703497
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c400f13c3c40cf1f03f00cfc000c3c030003f3ccfc
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcfc303fcc0fc3f3f3cf0833cef3cf4f00200f0b33ce
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 16665767497
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4fcf1f33f000f13c3c400fcf03f00f30000c3c030f3cc00cfc
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff3f3fccf38303fcc0fc0f0ef3c3803c203008fc023cf0833ce
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 16668967497
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cff303f03cff33ceccf0833ce0c0fc03c23c3c4f002303f00030f00c000fc003c433c2
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 16675367497
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ffbc020f08ffe33c7cfc03c40fc00c303033f3cf1
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 16678591497
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc008c0d33c7cf13334c3103c40fc00c3030c3f30f1
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c3f0ffb3fe3ffb03e03f8fc20f0b3c2ff0b0fe
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 16678599497
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3008cf1f3c4ccdc3f00f100c303003f30f1
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcffefffb03fff083fe0f0b3c23f0b3fe
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 16678631497
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c303003f0cf1
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbf3e0f0833e3cf83fe
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 16678663497
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003f00f1
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfef0083c233f83fe
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 16678671497
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003f00f1
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 16678679497
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ffbc020f08ffe33f4cf1f3c40fc00c303003c7cfd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 16678695497
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1f0f40f1fff3c3133c7cfc0ff00fc00c303033f0ffc
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f3ffbffef0fccfef3f83c2f3f7c02f0f83fe
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 16678703497
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3df3c43f133f7c3103c40fc00c30300ff0cf1
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ffbffe30fccfef3f83c2fff7c02f0f83fe
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 16678711497
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8c3f0ffbc020f08ffe33f4cf1f3c40fc00c303003c7cfd
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 16678719497
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2f0f4cfdf3f40f133c40fc00c3030f0c7cf1
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffe33fbcfe0ff8c3f
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 16681767497
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3ffbffef3fbc3e33f83fef008cf1f3c40fc00c303003c43c2
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 16812967497
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcf1c3c4cf1f00b0fcc0c703c00c303003f00f1
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03fff8c0330fc3fecffbfc2cf08fc2f0f8ffe
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 17452967497
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf1f0083c2f0c40f100c303003f0cf1
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 16691367497
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13ff3ffc33c4cfcf3f03f000c303003f03fc
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe0f0bc3e0ff8c3f
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 16694591497
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3334ff1ffc7ccdf3c40f133c40fc00c30300ff03f1
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffb3fe3ff8c3ff3f80fec3fb03ef0083c2f0f83fe
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 16694599497
noncomputable def c2675tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c3f03fc00c303003f33fc
noncomputable def c2675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc334ccd3fc7ff10337ccd
noncomputable def c2675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2675tll c2675tlr
noncomputable def c2675trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffbc3e33fbcfe3f0bfc2f0083c2cf08c3e
noncomputable def c2675trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ff30fc0fffff803fc0ff0ff
noncomputable def c2675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2675trl c2675trr
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2675t⟩
theorem c2675tll_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tll.values = true := by
  decide +kernel
theorem c2675tlr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tlr.values = true := by
  decide +kernel
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2675tll c2675tlr (by decide +kernel) c2675tll_closed c2675tlr_closed
theorem c2675trl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675trl.values = true := by
  decide +kernel
theorem c2675trr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675trr.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2675trl c2675trr (by decide +kernel) c2675trl_closed c2675trr_closed
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 16694631497
noncomputable def c2676tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x31404d2c00cf199dc0cff5f0043b8e5b09dcdfbf790040f4e5500064e5cdb001800cd140000000c00b18000300006a2f5cf001a39736c
noncomputable def c2676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0xd2c0006020000c518086ccf7e8851b3ef9a215cf70d70ad006ee3b175cf40270650063d350d4001395b410008e56d0579f0dfb71
noncomputable def c2676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 42716953) c2676tll c2676tlr
noncomputable def c2676trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x179fbe5ca20067e8bf3b3877ef98e197dfb8e7979cf7dca20008ec406863433d32e00095b180bd6400090e0004d4406b38433df4e
noncomputable def c2676trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x65f9a27bf73dc37afbc6ccf4e1971b3ee3865c65dfa27bf9dcd70dfd8634000b0ff6b270d77bdaf5c35de9dc270dfd9cf400d93f
noncomputable def c2676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 463089614) c2676trl c2676trr
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49530370) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 6 0xdfbef9c37c35d70270a2fe687e88e54e5ee33df3d30cf009003000), (unpackWindows 9 2 6 0x73d1b35e79dc19718d34b006000), c2676t⟩
theorem c2676tll_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tll.values = true := by
  decide +kernel
theorem c2676tlr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tlr.values = true := by
  decide +kernel
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 42716953) c2676tll c2676tlr (by decide +kernel) c2676tll_closed c2676tlr_closed
theorem c2676trl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676trl.values = true := by
  decide +kernel
theorem c2676trr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676trr.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 463089614) c2676trl c2676trr (by decide +kernel) c2676trl_closed c2676trr_closed
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49530370) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 16694663497
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3df3c43f133f7c3103c40fc00c30300ff0cf1
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ffbffe30fccfef3f83c2fff7c02f0f83fe
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 16694671497
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f40f133c40fc00c30300ff3cf1
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3f33fbcfef0083c2f0f83fe
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 16694679497
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd0fc4cfd0ff40f133c40fc00c30300ff3cf1
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe0f0bc3e0ff8c3f
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 16694695497
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0fc4cf1f3c4cfdfff03fc3ff03f000c303003f00f1
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff8c3ff3ffcfe0ff83c2fff7c02f0f8ffe
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 16694703497
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7cf10fc4cfd0ff00f100c303003f0cf1
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3ff0fbcfefff7c020f083fe
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 16694711497
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7cf10fc4cfd0ff00f100c303003f0cf1
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3ff0fbcfefff7c020f083fe
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 16697767497
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c7cf1f0083fc00c303003f00f1
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffe33fbcfe0ffbffe
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 16700967497
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc03c20cff8303f003c4f0f1000c3c030003f0f002
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 18003367497
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ff33c30c0fcf0030cf3b33ce0cf0cf0f1303f000f133cf00030f00c00f3c003f003c2
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 18035367497
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7ffc03c4cf103f03fc00c30300fc0ffc
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f0ff8ffefffbc3f
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 18048167497
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc03f00cfc20f0b3c2ff08cc203c70f1c3f0030c0f00fcc0c7cc2
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 18112167497
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3fcf08fc2ff0b0f1c00b0fc00c00fc03c43c2
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 18368191497
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f0f0b3c23f0b0f130370fc00c00fc03c7002
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 18368215497
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c2300fc0303c400d00c003c03f0c0d
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 18368223497
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03083c2300c0f100340fc00c003c00c4c0d
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 18368239497
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300c3c2000fc0330340f100340fc00c003c00c40c2
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 18368295497
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0bc0303c403003f0c3d
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 18368303497
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd03c43f100c00fc0ff0c3d
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f3ff7ffd0f0bc3f
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 18368319497
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c43c2
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 18451367497
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0e300fc0303c43c200c003c03f000e
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2697M : Machine 4 := unpackMachine4 18483367497
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c403003f03c2
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 18624215497
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33cfcf30f08ccdf337c3303f0f3cfcf3c3c00c3c300cf00f1
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 18624223497
noncomputable def c2699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2699tll c2699tlr
noncomputable def c2699trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2699trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2699trl c2699trr
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699tll_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tll.values = true := by
  decide +kernel
theorem c2699tlr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tlr.values = true := by
  decide +kernel
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2699tll c2699tlr (by decide +kernel) c2699tll_closed c2699tlr_closed
theorem c2699trl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699trl.values = true := by
  decide +kernel
theorem c2699trr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699trr.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2699trl c2699trr (by decide +kernel) c2699trl_closed c2699trr_closed
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 18624295497
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cfcfd0f08c3f03c4ffcfff00fc00c3c300ff0cfd
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 18624303497
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f43fc00c3c3003f00f1
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffff43c2f0cfc3f
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 18691367497
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cccce3f0bfc2f3383c203c70f1c3f0030c0f00fcf0c73c2
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 18697767497
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffccef0cf00e3f0bfc233383c2c3c4002f0c403003f30fc03c73c2
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 18700967497
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc33c0ffcceff08cce30cf3c2c3c43c2f0c403003f30fc03c4fc2
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 18713767497
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6b8c91a00000194c0800072b13027af25bdefa5ebc8005be97af202defa5ebcdef7be90000000ca040036b957c47ad20000a04009175cab000000000600003000379400257d72ac00006b958c9
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcf5defacf333d602eb3cccf596facf3019e5d7175ccf58000483019e000163c067df5c5d733d65bdf5980035f5c63e33d602df598067defae2e019e02eb8b806796fae2e000c5d718f8cf5def7d66
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890534649126) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbeb85d72f7d16fa01757bdcb7b80b7d72a00140018000), (unpackWindows 4 3 5 0x19e67ac0030000), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890534649126) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 18723367497
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 18729767497
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008cf1f3c7c3100c303003f00f1
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffef0cc3fef0f8cfef3f8ffe
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 18732967497
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfef0ccc3f03c43c200c00fcf0c4cfe
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 18739367497
noncomputable def c2709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cccfef3f8c3f03c7ffcf0c43fc00c00fc3ff03c2
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2709t⟩
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  decide +kernel
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 18745767497
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0f08cfef3fbc3100c00fc0ff00f1
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffffbc3330fccff
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 18748967497
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcfff3f83c233fbc3100c00fc03c7c33
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 18771367497
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1003c4f0f1ffcf03f3c3fcf000fcfccf0333c3ccf0f03c000c3c030fc0f00f3c
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f3cfcff3f3fc3cff0333c3cc33f3fcf3833ce3cf38f0ce00f0bf00efc338f033
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 18787367497
noncomputable def c2713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fcffe0f083fefffbcf103c4cf133f0030c0c00fcf3f3c02
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  decide +kernel
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 18803367497
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7ffc03c4cf103f03fc00c30300fc0ffc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc330f083fe3ff8c3f
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 19008215497
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343c20f34ccdf334fcd0ff3f3c03f033c00c03303cf00f1
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330ffcf3fccccf33fcfc3f
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 19008223497
noncomputable def c2716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c433103c40fc00c003c0cf03fc
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0df03430d3c340cd
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2716tll c2716tlr
noncomputable def c2716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc3303083c230ccf33
noncomputable def c2716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tll.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tlr.values = true := by
  decide +kernel
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trl.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trr.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 19008239497
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333fccc3c23f37fcdf0ccccdf3343fc00c00fc03c43cd
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cffff3f3ccff330fcf3f
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 19008295497
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fc3c2f0cfc3f33f7ffc03c43fc00c00fc3ff3cfd
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 19008303497
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff40f100c00fc0ff03f1
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0f0bc3330fccff
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 19008319497
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cfcfd0f080f100c00fc33f4c3f
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 19091367497
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bfcef3383c233383ce0ff3f3c03f033c00c03303cf00f1
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330ffcf3fccccf33fcfc3f
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 19123367497
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffcfef0cfc3f0f0bffc03c43fc00c00fc3ff0cfe
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 20480167497
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c230fc03003f00f1
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 21888175497
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcfc2300c3c2c334cc2cf0b0f1c0c40f103f003000f303cc3f00cd
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 21952175497
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3fcf0b0020f08fc203340f1c3c40fc00c003cc3f30cd
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 22016175497
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00cc033f083c2cf0800303340f1c3c40fc00c003cc3f30cd
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 21952183497
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f100370fc00c003c03f0031
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc2300c3c2c0080c2c30b3c2
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 22016183497
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f100370fc00c003c03f0031
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f000f003300f3c2030b0c20f08fc2
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 21763391497
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0800e03c403003f00cd
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 21769791497
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200380cd00c00fc03c4002
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 21779391497
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0800e03c403003f00cd
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 21785791497
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200380cd00c00fc03c4002
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 21795391497
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200f80f100c0c3003f00cd
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 21798591497
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f13034c3100c00fcc3f00f1
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8fc2c0083c2cf0803e
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 21801791497
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3c40cd30080f100c303003f0cf1
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe00fbc3e33f83fe
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 21811391497
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe0f0803e0ff80cd03c43f103f003003c03f00ff03cd
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 21814591497
noncomputable def c2737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0803e03c403003f00cd
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2737t⟩
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  decide +kernel
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 21760199497
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0803f03c403003f00cd
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 21760215497
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3c230fc0f100c033003f00cd
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 22464223497
noncomputable def c2740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337c0d0c34f0d03c400dfff00310cc4c0d
noncomputable def c2740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2740tll c2740tlr
noncomputable def c2740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c2f3343cd3f343c2
noncomputable def c2740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2740trl c2740trr
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2740t⟩
theorem c2740tll_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tll.values = true := by
  decide +kernel
theorem c2740tlr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tlr.values = true := by
  decide +kernel
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2740tll c2740tlr (by decide +kernel) c2740tll_closed c2740tlr_closed
theorem c2740trl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trl.values = true := by
  decide +kernel
theorem c2740trr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trr.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2740trl c2740trr (by decide +kernel) c2740trl_closed c2740trr_closed
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 22656223497
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340cd0c34c0df034f0d03c40310cc433c00c003c03f000d
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f33cfcf3f0ffc333ccc3c2f3340c230cff33
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 21760231497
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f083cd0c08c3f0fc43fc03c43f000c00f003f00cd
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 21824239497
noncomputable def c2743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0c3cd0f08c3f0fc43fc03c43f000c00f003f00cd
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2743t⟩
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  decide +kernel
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 21888239497
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0830303c403003f00cd
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 21952239497
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc3370fc00c003c03f00f1
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0f3033c0cfc2c3083c2cf08c03
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 22016239497
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0c0c300fc0cd00c00fc03c43c2
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 22272239497
noncomputable def c2747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3c20c0cc3f03c40cd00c033003f0002
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2747t⟩
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  decide +kernel
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 22464239497
noncomputable def c2748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3330f343c230fc3fc03c4ff000c0cf003f00cd
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2748t⟩
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  decide +kernel
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 22656239497
noncomputable def c2749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f33ccc3f0cfcccd0f080f100c00fc0334333
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2749t⟩
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  decide +kernel
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 21952255497
noncomputable def c2750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fff0bc03cf0b0020f08fc203f40f1c3c40fc00c0c3cc3f30fd
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  decide +kernel
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 22016255497
noncomputable def c2751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff003f00ffc2cf08fc2000f0fdc3c40fdc3f003030f00fc03c43c2
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  decide +kernel
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 22336255497
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f00c0f100c0c3c03f00fd
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 22976255497
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3f00f103f40fc00c0c3cf0f0cfc
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3c20ff4ffdfff7c33
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 21766663497
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c00fcc3f3c31
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033b0ce333b3c203f70fd0f08fc2
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 21769863497
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff00e333b3c200083c23f080fdc3c4c3df0c403003f30fc03c70fd
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 21773063497
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3dffc4c3d03f43f133c7cf1f0c403003f03fc03c4ff1
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3fcc3f03fccffff383ce3f38ccefff43c2f33b03f
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 21785863497
noncomputable def c2757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c43fc00c033003f3c31
noncomputable def c2757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3d30f7c3d3cf40fd
noncomputable def c2757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2757tll c2757tlr
noncomputable def c2757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800efff40020f08c0e
noncomputable def c2757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fffce333bcce3f38c3f
noncomputable def c2757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2757trl c2757trr
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2757t⟩
theorem c2757tll_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tll.values = true := by
  decide +kernel
theorem c2757tlr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tlr.values = true := by
  decide +kernel
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2757tll c2757tlr (by decide +kernel) c2757tll_closed c2757tlr_closed
theorem c2757trl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trl.values = true := by
  decide +kernel
theorem c2757trr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trr.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2757trl c2757trr (by decide +kernel) c2757trl_closed c2757trr_closed
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 21789063497
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd3cf4c3df0f7f3df3c7f3103c43fc00c00fcf0c7ff1
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfcc3f0cfff3f3f38ccef33bffd0ff4ffd0f0bfce
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 21798663497
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe30fc0fd0f08cfe03c4c3d00c00fcf0c7c3d
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 21801863497
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33c7cf130f7c3100c303003f00f1
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe0f0bc3e33f83fe
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 21805063497
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33fbcfd0f0bcfe03f4c3df0f7c3100c00fc03c4cfd
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 21811463497
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3ff3ffc00c00fc0ff3c31
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcfe30fccfffff43c2f3f43fd3ff4cfe
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 21814663497
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fccfef3fbffd0ff4ffd0f08cfdf0f40fd03c403003f3c3130f7cfd
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 21817863497
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfdf0c40f100c00fc0ff0c3d
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe30fccfff3f83fefff43c233f8ffe
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 21821063497
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fdf0c40f100c00fc0ff03f1
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff33fbcfe3ff7ffd0f08c3f
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 21763471497
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c230383ce03c4cf100c303003f00fd
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 21769871497
noncomputable def c2767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e30ff3c2c0083c23f0b0f103f70fc00c00fc03c70fd
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2767t⟩
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  decide +kernel
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 21785871497
noncomputable def c2768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0800e30380fd00c00fc03c4002
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2768t⟩
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  decide +kernel
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 21789071497
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e00fc0fd00c00fc03c43c2
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 21795471497
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e30ffcfd0f08c3e03c40fd00c3c3003f0cfd
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 21798671497
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf1f0f40fdf0c40f100c303003f0cf1
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3fe3ffbffef0f8cfef0083c230fbcfe
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 21801871497
noncomputable def c2772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcf103f40f100c303003f0cf1
noncomputable def c2772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe30fbc3e33f83fe
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2772t⟩
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tl.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tr.values = true := by
  decide +kernel
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 21811471497
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 21814671497
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 21817871497
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03f80fd00c00fc03c43c2
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 21821071497
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f33f8ffe03fc3c203f43fd03c403003f03fc0fc4c3e
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 21760279497
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c3f03c403003f00fd
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 21760295497
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff43c230fc0f10fc40fc00c03f00ff00fd
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 21760303497
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fd0f08c3f03c43f100c00fc0ff00fd
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 21760311497
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c3f03c403003f00fd
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 21824319497
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 21888319497
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 22016319497
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43f103f43fc00c00fc03c43c2
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 22272319497
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0f083fd0c083c30fc43fc03c43f000c00f003f00fd
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 22464319497
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f103f4cfd0ff0ffc00c00fc33f00f1
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0f083f330fccff
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 22528319497
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fccffd0f08c3f33f43f103f43fc00c00fc03c43fd
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 22656319497
noncomputable def c2787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3c20fccc3f03c40fd00c00fc0ff03fd
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2787t⟩
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  decide +kernel
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 22912319497
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3c20fccc3f03c40fd00c00fc0ff03fd
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 23171367497
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce300cfc20f0b3c2033b0f1c0c40f103f003000f303cc3f0cc2
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 23811367497
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fccce30cc0cecf08fc2c33b0f1f0c40f103f003000f303cc3f03c2
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 23046575497
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403003f000d
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 23046591497
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2033800d00c00fc03c4002
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 23046615497
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403003f000d
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 23046631497
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2033800d00c00fc03c4002
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 23046663497
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203380f100c00fc30c403d
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 23046695497
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0ce0ff43c20f3803d03c43f103f003003c03f00ff00fd
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 23046703497
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403003f003d
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 23049767497
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e033800200c00fc03c43c2
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 23180967497
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc338c0300fcfc233083c2cf080ce
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 23820967497
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080f1c3c40c203f30fc00c003cc0f3c31
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3300ff03f033b0ce0f0b3c23f08cce
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 23059367497
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fc0f100c033003f03c2
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 23126567497
noncomputable def c2802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2802tll c2802tlr
noncomputable def c2802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcfc3300cf03330cc3f
noncomputable def c2802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2802trl c2802trr
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2802t⟩
theorem c2802tll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tll.values = true := by
  decide +kernel
theorem c2802tlr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlr.values = true := by
  decide +kernel
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2802tll c2802tlr (by decide +kernel) c2802tll_closed c2802tlr_closed
theorem c2802trl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trl.values = true := by
  decide +kernel
theorem c2802trr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trr.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2802trl c2802trr (by decide +kernel) c2802trl_closed c2802trr_closed
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 23254567497
noncomputable def c2803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f033cccf00fc0fc003c00c033003c303c
noncomputable def c2803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f10fc73f1ccc4f31cff0c310cc40f1
noncomputable def c2803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2803tll c2803tlr
noncomputable def c2803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33b00ecc380ce0f0b3c2030b0c23308fc2
noncomputable def c2803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccc3cf38c033c0cfc3
noncomputable def c2803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2803trl c2803trr
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2803t⟩
theorem c2803tll_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tll.values = true := by
  decide +kernel
theorem c2803tlr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tlr.values = true := by
  decide +kernel
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2803tll c2803tlr (by decide +kernel) c2803tll_closed c2803tlr_closed
theorem c2803trl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trl.values = true := by
  decide +kernel
theorem c2803trr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trr.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2803trl c2803trr (by decide +kernel) c2803trl_closed c2803trr_closed
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 23318567497
noncomputable def c2804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc40fcc3f033c00c003cc0f333c
noncomputable def c2804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08cc20f080c23cc40f1c3c70c2
noncomputable def c2804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2804tll c2804tlr
noncomputable def c2804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f003033b0ce000cc03
noncomputable def c2804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccff03fc30ccc300fcc3f
noncomputable def c2804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2804trl c2804trr
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2804t⟩
theorem c2804tll_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tll.values = true := by
  decide +kernel
theorem c2804tlr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tlr.values = true := by
  decide +kernel
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2804tll c2804tlr (by decide +kernel) c2804tll_closed c2804tlr_closed
theorem c2804trl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trl.values = true := by
  decide +kernel
theorem c2804trr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trr.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2804trl c2804trr (by decide +kernel) c2804trl_closed c2804trr_closed
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 23065767497
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f383c20338c3f0fc43fc03c43f000c00f003f0302
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 23196967497
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f033830303c403003f03c2
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 23836967497
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33303383ce30fccf13fc43fc00c00fc03c43c2
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 24156967497
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc3c200c00fc03c40ce
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 23203367497
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c0c40f1c3c40fc00c303c30f30fc
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c03f00ffc20f0b3c23f080fe
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 23267367497
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3fbc03ff0b3c23f080fec0080f1c3c40fc00c0c3cc3f03c2
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 23843367497
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f03f8cfef3fbc3103c7c3c00c0c3c03f03c2
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 23907367497
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7cfc03c4cf1f0f00fc00c303030f0cfc
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffef0ccc3ff3f83fe0f080fe33f8ffe
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 23078591497
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe30fcfc20f0b3c203fb0f130370fc00c00fc03c7002
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 23078631497
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0803e03f80f100c00fc30c4c0d
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 23078663497
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe30fc3c203f8cfe03c4c3d00c00fcf0c7c3d
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 23078671497
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf130f7c3df0c40f100c303003f0cf1
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3fe3ffbffe03f8cfef0083c2f0fbcfe
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 23078695497
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403003f0c3d
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 23078703497
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe3ff43c20ff8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 23078711497
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403003f0c3d
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 23078719497
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe30fcc3d00c00fc03c43c2
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 23081767497
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bcf1f0080f100c303003f0cf1
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfef0f80fe33f83fe
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 23084967497
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403003f03c2
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 23091367497
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f83fe30fc0f10fc40fc00c03f00ff03c2
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 23094567497
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff8c3f03c43f100c00fc0ff03c2
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 23097767497
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403003f03c2
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 23804967497
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c43c203f83fc00c00fc33f0ffc
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ff83f330fccff
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 24188967497
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83f330fc3f10f083fc00c00fc03c40fe
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 24384167497
noncomputable def c2828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f03c403003f03c2
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2828t⟩
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  decide +kernel
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 24448175497
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd03f30fc00c003cc0f3031
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc330fc0ff300c3c30f0b3c23f0b3c3
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 24448215497
noncomputable def c2830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03c40cd00c033003f03c2
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2830t⟩
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  decide +kernel
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 24448231497
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f10fc40fc00c00f00fc03fc
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0c083c20f0c0ff
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 24448295497
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20f0c0ff03f40f10fc40fc00c03f00ff03fd
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 24448303497
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43f103f43fc00c00fc03c43c2
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 24531367497
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03c43c200c033003f00ce
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 24534567497
noncomputable def c2835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcccf00fcc3f003cc0f00f000c03300fc033c
noncomputable def c2835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3f1c00b30203c70f10cc73313cc43f1
noncomputable def c2835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2835tll c2835tlr
noncomputable def c2835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f0ce0f3b3cec03b30e0f0b3c23f080ce
noncomputable def c2835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30fcf3f0f0f3c33f0c0ff
noncomputable def c2835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2835trl c2835trr
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2835t⟩
theorem c2835tll_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tll.values = true := by
  decide +kernel
theorem c2835tlr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tlr.values = true := by
  decide +kernel
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2835tll c2835tlr (by decide +kernel) c2835tll_closed c2835tlr_closed
theorem c2835trl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835trl.values = true := by
  decide +kernel
theorem c2835trr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835trr.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2835trl c2835trr (by decide +kernel) c2835trl_closed c2835trr_closed
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 24547367497
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0020f0b3c2c3f00f100c0c3c03f30f1
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffc330fc0ff0f0f3c303fb0fef00cfc3
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 24563367497
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3fe0f0c0ff0f080f10fc40fc00c03f00ff00fe
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 24566567497
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff03f83f10f083fc00c00fc03c43fe
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 24768255497
noncomputable def c2839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0f3c30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d03c403df0f4ffcfff3cfc03f0cfc0ff0331
noncomputable def c2839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2839tll c2839tlr
noncomputable def c2839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03330fc030f08c033c0cffdfff7cfd03f4cfd0ff40c2
noncomputable def c2839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cfffc30f0cfc330fff3f
noncomputable def c2839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2839trl c2839trr
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2839t⟩
theorem c2839tll_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tll.values = true := by
  decide +kernel
theorem c2839tlr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tlr.values = true := by
  decide +kernel
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2839tll c2839tlr (by decide +kernel) c2839tll_closed c2839tlr_closed
theorem c2839trl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839trl.values = true := by
  decide +kernel
theorem c2839trr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839trr.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2839trl c2839trr (by decide +kernel) c2839trl_closed c2839trr_closed
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 24768271497
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ff303f003fc33c30cf0803c30c0fc0cc2003c40f3d303f0003003cf000fc03cc403c2
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 24832167497
noncomputable def c2841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20f0c0ff0fc43fc03c43f000c00f003f0302
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2841t⟩
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  decide +kernel
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 25024167497
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f303c43c20ff003003f0cfc3ff0c3f
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 25088239497
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30fc3f300fc33f0f08f0d33340f100c00fc30340f3
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 25088279497
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f33ff43c203c403003f03fc33f4c3f
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 25088295497
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fccfd3ff43fc00c00fc03c43c2
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 25088303497
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20fcc0ff0ff43f133f43fc00c00fc03c4ffd
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 25088319497
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fccfd3ff43fc00c00fc03c43c2
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 25171367497
noncomputable def c2848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c00cf0333c3ccf0f03c000c3c0300c0f3f03c
noncomputable def c2848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c23c3c7f0f1fc00800fc0fcf0ff3cffcf000f1
noncomputable def c2848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2848tll c2848tlr
noncomputable def c2848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333cf3bf3ce3c0cff0cefc03830ce3c33833ce
noncomputable def c2848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff3f30c0fc33f33c3cff0f300fccf3f3
noncomputable def c2848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2848trl c2848trr
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2848t⟩
theorem c2848tll_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tll.values = true := by
  decide +kernel
theorem c2848tlr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tlr.values = true := by
  decide +kernel
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2848tll c2848tlr (by decide +kernel) c2848tll_closed c2848tlr_closed
theorem c2848trl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trl.values = true := by
  decide +kernel
theorem c2848trr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trr.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2848trl c2848trr (by decide +kernel) c2848trl_closed c2848trr_closed
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 25187367497
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0083c233c7ffc03c7cf10ff0cfcf3f3c3c00c303003f0ffc
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330ffffe0ff8ffef0cfc3f
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 25203367497
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc3c233f83fc00c00fc03c4ffe
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 25408167497
noncomputable def c2851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc3f10f083fc00c00fc03c43f3
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2851t⟩
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  decide +kernel
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 25472167497
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff03c43c200c00fc0ff03f3
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 140991597
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c300380c20f0800303340f100340fc00c003c00c4002
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 163391597
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c200f80f100c0c3003f00cd
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 172991597
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cdc3f303100c303c03f00f1
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c33f0803e33083c2cf08c03
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 3968199597
noncomputable def c2856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c20f0c0cd00c00fc03c4002
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2856t⟩
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  decide +kernel
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 147463597
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc433f13cfc43cf13c3c40cf13f3c400f1033f0f03103cf0003003cc0033c003f030f1
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30ff380cc30cf3830ce00f380fce033f43f3d003f4333d0c0f4033d03cf403c2
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 147471597
noncomputable def c2858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33f000f303cccc0f3000c30300cc30f0
noncomputable def c2858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4ff100f703d03c70f1c3f03fccff0cf1
noncomputable def c2858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2858tll c2858tlr
noncomputable def c2858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc23038cc20f0b3c2cff4c0203f70fd0ff4f02
noncomputable def c2858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c33f380c333383cecf3b0c3
noncomputable def c2858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2858trl c2858trr
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2858t⟩
theorem c2858tll_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tll.values = true := by
  decide +kernel
theorem c2858tlr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tlr.values = true := by
  decide +kernel
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2858tll c2858tlr (by decide +kernel) c2858tll_closed c2858tlr_closed
theorem c2858trl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trl.values = true := by
  decide +kernel
theorem c2858trr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trr.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2858trl c2858trr (by decide +kernel) c2858trl_closed c2858trr_closed
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 163471597
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0f0fcfd0f08c3e03c40fd00c3c3003f0cfd
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 179471597
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30f08c3e03c403003f00fd
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 3968279597
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcf0cfc33f083c2cf083c3c3f70f103f70fc00c00fc03c7002
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 7808279597
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c403dc0f70fcc0c703c00c003c03f00f1
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3303ccc30f0f3c3300c0c30f0b3c23f0b0c3
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 20608279597
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 198599597
noncomputable def c2864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30f080ce000c00d00c00fc03c4002
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2864t⟩
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  decide +kernel
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 198679597
noncomputable def c2865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0ce3f080ce300c3c200f700203c403003f30fcc3c73c2
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2865t⟩
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  decide +kernel
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 2764967597
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c00f000c00e03380c303080f100080fc00c003c00c43c2
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 15564967597
noncomputable def c2867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0f0c0f100c00fc30c43c2
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2867t⟩
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  decide +kernel
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 5347367597
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0fe000c3c303c400200c0c3c03f03c2
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 7907367597
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c203f83c33cf00fc00c033030f00f1
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 10467367597
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c00c00f00fc00fc
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c0fe0fc43020f083fe
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 14307367597
noncomputable def c2871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c0c3c03f03c2
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2871t⟩
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  decide +kernel
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 18147367597
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0020f0b3c2c3f00f100c0c3c03f30f1
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffc330fc0ff0f0f3c303fb0fef00cfc3
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 20707367597
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff03f83f10f083fe3ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 21987367597
noncomputable def c2874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0ff83c203f83c303c43fc3ff00fc00c0c3c33f03f1
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2874t⟩
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  decide +kernel
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 23267367597
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c0c3c03f03c2
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 24547367597
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c0c3c03f03c2
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 230599597
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0fe3f080fec00c3c2303400203c403003f30fcc3c73c2
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 230679597
noncomputable def c2878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c230f70020f080f100c00fcc3f30f1
noncomputable def c2878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc03ff080fec3f83c3
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2878t⟩
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tl.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tr.values = true := by
  decide +kernel
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 2796967597
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f1c008cc2c3f303100c303c03f00f1
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c3cf0cfc3c3f8c033f0b03e03f8cc3
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 7916967597
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0f1c0083c203f30fc00c003cc0f00f1
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3303ccc30f0f3c3300c0c3c0f80fec3fb0c3
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 15596967597
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3f83c303c43c200c00fcf0c40fe
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 20716967597
noncomputable def c2882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c303c403003f03c2
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2882t⟩
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  decide +kernel
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 2816191597
noncomputable def c2883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20f0c00d00c00fc03c4002
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2883t⟩
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  decide +kernel
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 4102567597
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c30f0800e0f0c0f100080fc00c003c00c40c2
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 14336167597
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303f003030f00f1
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 15616191597
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0f3c23f0b3c3c00b0f130370fc00c00fc03c43c2
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 15616199597
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c3000f003cf0f3c230343c203c403003f30fcc3c4fc2
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 15616255597
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff0f0fcfd0f080fff0f40f130f7c3c00c3c3003f0cfd
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 15616279597
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc230f43c2cf080f100c00fcc3f30f1
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3000f003f00f3c3
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 15616295597
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 15616303597
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f083fd3ff43c303f43f130f43fc00c00fc03c4cfd
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 15616319597
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 16915367597
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf10c3c40cf1033f00c3c003f000f133fc0cf3030fc0cc30000c0c03003cc0003c
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff030fc00ff00f0c0fce0030c003f0fc38300e0f0383f020c0083c0200f0803ce
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 16947367597
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f03c2
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 4556967597
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0ce0fcc00f03c400200c00fc33f03c2
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 4588967597
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f1c0083c233f3cfc00c00fcc3f00f1
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303c3cfcf3f3f303fb0fe0fccff3
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 17372967597
noncomputable def c2897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f13c3f3c0fc0c3f3f0fc003f0f03cfc0f0c03c000c3c030f00f0c0fc
noncomputable def c2897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3c338f00e3cf0bf3c2fc03bf0c200f0830c23c00bf0023c30833c2
noncomputable def c2897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2897tll c2897tlr
noncomputable def c2897trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc033f0c0fcf3f3fcfccf03f00fccf0f3fc3cff3ce0cf38f3ce0c3cc33f3
noncomputable def c2897trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffcff3fffcfc0f3f3ccfff33f0fcfc30ff
noncomputable def c2897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c2897trl c2897trr
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2897t⟩
theorem c2897tll_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tll.values = true := by
  decide +kernel
theorem c2897tlr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tlr.values = true := by
  decide +kernel
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2897tll c2897tlr (by decide +kernel) c2897tll_closed c2897tlr_closed
theorem c2897trl_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897trl.values = true := by
  decide +kernel
theorem c2897trr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897trr.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c2897trl c2897trr (by decide +kernel) c2897trl_closed c2897trr_closed
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 18624215597
noncomputable def c2898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3c0cf3cf000c3c30fcc3ff0
noncomputable def c2898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfff00f133343fc03f0cfcf3f0ffc
noncomputable def c2898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2898tll c2898tlr
noncomputable def c2898trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3cc3f3ffcff33ff343c2f0cc0f3
noncomputable def c2898trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2898trl c2898trr
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2898t⟩
theorem c2898tll_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tll.values = true := by
  decide +kernel
theorem c2898tlr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tlr.values = true := by
  decide +kernel
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2898tll c2898tlr (by decide +kernel) c2898tll_closed c2898tlr_closed
theorem c2898trl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898trl.values = true := by
  decide +kernel
theorem c2898trr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898trr.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2898trl c2898trr (by decide +kernel) c2898trl_closed c2898trr_closed
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 18624223597
noncomputable def c2899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c340f10034c0d3ff3ffc33f3cfc0ff0031
noncomputable def c2899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2899tll c2899tlr
noncomputable def c2899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f3cc3c2f0cff333f37fcdfc34ccdf3340c2
noncomputable def c2899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3fffccc3ff0fc0ff
noncomputable def c2899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2899trl c2899trr
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2899t⟩
theorem c2899tll_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tll.values = true := by
  decide +kernel
theorem c2899tlr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tlr.values = true := by
  decide +kernel
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2899tll c2899tlr (by decide +kernel) c2899tll_closed c2899tlr_closed
theorem c2899trl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899trl.values = true := by
  decide +kernel
theorem c2899trr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899trr.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2899trl c2899trr (by decide +kernel) c2899trl_closed c2899trr_closed
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 18624295597
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c3003f03fc
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0f0bc330fcccff
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 18624303597
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f10fc4cfd33f03fc00c3c3003f0ffc
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffff43c2f0cccff
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 787375597
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4f0f1003f00f3c33cf00cfcf3fc3c3f033fc00f30000c3c03030fc0c03c
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cc03f30c3cc0fce0ff380cf300f0830cd0f3343f0d3ffc4f00d3fc3433ce
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 787391597
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3c2003b00e03c40cd00c0c3003f0ccd
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 803391597
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3f00f100c0c3003f30f1
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03ecf08fc2ff0b03e
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 819391597
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fecff80fe3f343c2c0fb0fe
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 828991597
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08ccdf33700203c70f100c00fcc3f3c0d
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33f0bfc2c0fbcf3
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 2048199597
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cff3ffcc3f33f0bfc2cfcc3c23337ccd03c403003f30fcc3c73c2
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 4608199597
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8ccdf3340f100c00fcc3f30f1
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff3ffcc3f3cf08fc2ff0b3f3
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 8448199597
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3c20fcc00f03c40cd00c0c3003f0ccd
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 14848199597
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3f00f100c0c3003f30f1
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3cf08fc2ff0b3f3
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 21248199597
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f343c20fcc0ff
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 8448255597
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff033cfcf00fcf3c3ff000c3c30fcc3c3c
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f30fccccf33f4ffd03c4c3d3cf43c2
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 9728255597
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff00fc0cf3f3c33f003c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf03cc0c20f083f30ff4f3d33f4c3d0cc40f10cf4ffd
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 21248255597
noncomputable def c2914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c233f4ffd0fcc3fcfff00fc00c3c3cf3f00f1
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2914t⟩
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  decide +kernel
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 22528255597
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c3c03f3cfc
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c233f43fd3ff43f3
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 803471597
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f43c2f0f80f100c3c3003f0cfd
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 4608279597
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008cfdf3f40f100c00fcc3f30f1
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cff3ffcc3f3cf08fc2ff0b3f3
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 8448279597
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033c3c20fcfc0f03f00f100c033030f0cfd
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 14848279597
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43c20fcc0f100c3c3003f0cfd
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 21248279597
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f33ff43c2f0fc3f13ff00f133f00300fc00fc0ff0cfd
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 22528279597
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0f083f303c403003f0cfd
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 25088279597
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0f08cfd3ff43fc00c00fc03c43f3
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 838615597
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcf30d03343c203f00f100c0c300cc300d
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 838695597
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f3b3fdc3f43fd0f083f10ff00f13fc003033c03f003f303d
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 16204967597
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc230c40f100c00fcc3f30f1
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3c338ccef33b3f3
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 854639597
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf13fc433103f03fc03c73f000f333000c3030c3c033c
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce33383ce00cc3c23038f020c34c020308f0e
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 5987367597
noncomputable def c2927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c3030f0f30fc
noncomputable def c2927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbfc233fb3c2f3c4c020f08fc2
noncomputable def c2927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2927tll c2927tlr
noncomputable def c2927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfccff3ffcc033cff8ffefff83f3
noncomputable def c2927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2927trl c2927trr
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tll_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tll.values = true := by
  decide +kernel
theorem c2927tlr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tlr.values = true := by
  decide +kernel
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2927tll c2927tlr (by decide +kernel) c2927tll_closed c2927tlr_closed
theorem c2927trl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927trl.values = true := by
  decide +kernel
theorem c2927trr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927trr.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2927trl c2927trr (by decide +kernel) c2927trl_closed c2927trr_closed
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2928M : Machine 4 := unpackMachine4 12387367597
noncomputable def c2928tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0c0f0333c0c330000c0c030330c0cf30
noncomputable def c2928tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf3f33c3fcf3fc3c3c0f3f03c3f0f0f33c
noncomputable def c2928tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c2928tlll c2928tllr
noncomputable def c2928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c400f10c3c43ffcfcff0cffcffff0c3fc0f3f3fcfc033f0c0fc0c3f3f0fc333f033fc
noncomputable def c2928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2928tll c2928tlr
noncomputable def c2928trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0803c20cf0833020ffc430020f0083f02
noncomputable def c2928trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ffe3fff803fe3c3f83cfe3f3f8f3fe
noncomputable def c2928trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2928trll c2928trlr
noncomputable def c2928trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf03f3cfccf3c33c3ccf00f3c3f0f00c3c330f0ffcc0f3300fcc33f30303c30cf
noncomputable def c2928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2928trl c2928trr
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2928t⟩
theorem c2928tlll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlll.values = true := by
  decide +kernel
theorem c2928tllr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tllr.values = true := by
  decide +kernel
theorem c2928tll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c2928tlll c2928tllr (by decide +kernel) c2928tlll_closed c2928tllr_closed
theorem c2928tlr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlr.values = true := by
  decide +kernel
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2928tll c2928tlr (by decide +kernel) c2928tll_closed c2928tlr_closed
theorem c2928trll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trll.values = true := by
  decide +kernel
theorem c2928trlr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trlr.values = true := by
  decide +kernel
theorem c2928trl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2928trll c2928trlr (by decide +kernel) c2928trll_closed c2928trlr_closed
theorem c2928trr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trr.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2928trl c2928trr (by decide +kernel) c2928trl_closed c2928trr_closed
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 14947367597
noncomputable def c2929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfe0fcc0f100c3c3c03f03c2
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  decide +kernel
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 18787367597
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f080f133c7cf103f0cfc00c3030f0f3cfc
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 21347367597
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0f08cfe0fcc3fcfff00fc00c3c3cf3f00f1
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 23907367597
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c3c03f3cfc
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0f08cfe0ff83f3
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 25187367597
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cff03c43fcfff00fc00c3c3cf3f03c2
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 8556967597
noncomputable def c2934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033ccfe0fcfc0f03f00f100c033030f03c2
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  decide +kernel
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 16236967597
noncomputable def c2935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe0fcc0f100c00fcf0c43c2
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  decide +kernel
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 21356967597
noncomputable def c2936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f333f8ffef0fc3f13ff00f133f00300fc00fc0ff03c2
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  decide +kernel
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 2195367597
noncomputable def c2937tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c2937tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c43fcfcf00fcc3f33fc
noncomputable def c2937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2937tll c2937tlr
noncomputable def c2937trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cfcf30fcffce0f083ce3f380f3
noncomputable def c2937trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ff0f303fc0f3c3c0cf
noncomputable def c2937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2937trl c2937trr
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tll_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tll.values = true := by
  decide +kernel
theorem c2937tlr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tlr.values = true := by
  decide +kernel
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2937tll c2937tlr (by decide +kernel) c2937tll_closed c2937tlr_closed
theorem c2937trl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937trl.values = true := by
  decide +kernel
theorem c2937trr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937trr.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2937trl c2937trr (by decide +kernel) c2937trl_closed c2937trr_closed
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 2227367597
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4ffcfff0cf10ff00fcc3f03f000c3030c0f33fc
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcfffe0ff8ffe33cfff3
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 3456175597
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3ff083f33fcf3c2c0343c203c403003f30fcc3c4fc2
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 3456191597
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b00d00080f100c00fcc3f30f1
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f33f0bfc20fccff3
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 3456215597
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333f30d03343c203f00f100c0c300cc300d
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 3456295597
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f3fdc3f43fd0f083f10ff00f13fc003033c03f003f303d
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 4742567597
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2c0080c2c30803103c40fc00c003cc3f30f1
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffccc0fc3cc3f3ff0b00e03cf3f3
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 4790567597
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0ffb03ec3fb3fe3fc4cf10fc43fc00c00fc03c43c2
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 9856239597
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c200cc30d3037c0d030803103c433c00c003c03f000d
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3cccf303fc0f3c3fcf30fcff33f0ccf3303cc00f
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 14976167597
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0f083f303f0030f0f00f1
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 16256191597
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bc0dc0080f100c00fcc3f30f1
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f33f0bfc20fccff3
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 16256199597
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0343c2cf080f100c00fcc3f30f1
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3c0ccc33f0cf3f3
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 16256255597
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f43c20fcc0f1f0f7c3c00c3c3003f0cfd
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 16256279597
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcfc3d00c00fc03c43c2
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 16256295597
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c23ff7ffd0fcccfd03c7c3d0ff003003f0cfc3ff3cfd
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 16256303597
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff43fd3ff43c233f43f1f0f43fc00c00fc03c7cfd
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 16256319597
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0f083f303c403003f3c3d
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 17555367597
noncomputable def c2954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333cc0f0c3cf0f30f0cfc033000c3030ccc003c
noncomputable def c2954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00bf02f3c4ff1ffc73fc03c70fcfcf00fc0ff0cf1
noncomputable def c2954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2954tll c2954tlr
noncomputable def c2954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf30f38fceff38f0efc38c0e0f0bfc2f03bcce
noncomputable def c2954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff30fccff330fff3f
noncomputable def c2954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2954trl c2954trr
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2954t⟩
theorem c2954tll_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tll.values = true := by
  decide +kernel
theorem c2954tlr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tlr.values = true := by
  decide +kernel
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2954tll c2954tlr (by decide +kernel) c2954tll_closed c2954tlr_closed
theorem c2954trl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954trl.values = true := by
  decide +kernel
theorem c2954trr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954trr.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2954trl c2954trr (by decide +kernel) c2954trl_closed c2954trr_closed
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 17587367597
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef3f8ffe0fcfc3e03c43c20ff003003f0cfc3ff0cfe
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 22656239597
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f34fcd0f080f100c00fc0ff0ccd
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc33f0fccff3f0fff3f
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
