import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1556M : Machine 4 := unpackMachine4 10253071457
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x18077bd8dc000da0007dec80031a003bdec80001800fbd8dcc453a00000eb001a3a00003ec80000000000180345260000018000006000038940623a0001dec8
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x311003bd4f50000600fbdbe900018077bdbe9003110007d4f5000d10007dbe9000d10000048d01a2900003b99062290001dbe900311003bdbe9
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xd100072d5200018077b2d3a0000600fb774600018077b774600311003b7a26062290000cd2a0000000065302000001f7b7c1a000d100077a260000600fb2d3a
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xc452a00000677062340001d95f000ce0007d95f0030e003bd95fc452a0000060f00000ef7b7c620622900003576062290001d57601a340000395f
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3371553205586) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28763395982082) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x77bd00fbd003bd0007d0001d0000300000), (unpackWindows 7 4 5 0x1800311000d10622901a290000600000), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 3) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 3) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 3) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 3) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 3) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 3) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3371553205586) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 3) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28763395982082) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 15373071457
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008cf1f3c4c3dc3f00f100c303003f30f1
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f3bfce03fc3cecf08fc2ff0b3ce
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 20493071457
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf38c0ff03ff4f00200f0800f13c3c433f0000c3c030003f0303d
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 21773071457
noncomputable def c1559tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc38c72c40000003281019e0001234cf48003a99002c38c5f9000b2e317e400000000601e930000180000c000de5000b7e317e4
noncomputable def c1559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33d20000c0816783f1cc9b3f6002f3c6cfd801fcf1059e0fc77140678071cc9002df8c72c41678071dc5059e05c77141678171cc9
noncomputable def c1559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3001228465) c1559tll c1559tlr
noncomputable def c1559trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x59e05e65bacfd800be46b3f6007f9180004639b5a002cb8e58f800b7e3963e000118e6c680678075926000c38e58facfd8003e46
noncomputable def c1559trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fbe0000fff059805c639c16603f18e7b3e4007e39ecf9000b8e77ef8000163dfbe0000faf33e4000e35c06600718e7
noncomputable def c1559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96506714478) c1559trl c1559trr
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xf83f1fc62b8c4718817100e2002c0018000), (unpackWindows 7 3 5 0x167ec00b02cf019e67a40030000), c1559t⟩
theorem c1559tll_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tll.values = true := by
  decide +kernel
theorem c1559tlr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tlr.values = true := by
  decide +kernel
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3001228465) c1559tll c1559tlr (by decide +kernel) c1559tll_closed c1559tlr_closed
theorem c1559trl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559trl.values = true := by
  decide +kernel
theorem c1559trr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559trr.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96506714478) c1559trl c1559trr (by decide +kernel) c1559trl_closed c1559trr_closed
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 23053071457
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008cf1f3c4c3dc3f00f100c303003f30f1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f3bfce03fc3cecf08fc2ff0b3ce
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 3869071457
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cf00200f0833ce003c4f0f1000c3c030003f0303d
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 7709071457
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66800048d3352000e665a9b4eb3ab80000000ca040003951281000ce545a500004dca89800000000601a930000180000c000da51a9b0073ab8
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30e6e537000d59b94dc066ceb3726335239baca8cd4d66eb2a00000194c080002a25302335239d6764cd4d6759d933520000c080668073726
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27596203205) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b3a8e759d6601cdca8d66e1cdd37280018000), (unpackWindows 4 3 5 0x19a66a40030000), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27596203205) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 10269071457
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4fcf1f33f000f13c3c400fcf03f00f30000c3c030f3cc00cfc
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fcf0f3cf0833ceccf380c023f00b3f3dcc0f43f3d3c00803c2
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 14109071457
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380f3f03ff4f00200f0800f13c3c433f0000c3c030003f0303d
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 16669071457
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cff33ce03cff33c200f0833c20cf3b303d3c3c4303d303f00030f00c000fc003c4f002
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 20509071457
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x197787bb34067de0d4d5019e00012340000003281000106d4a04cf48003b995f7401df3000005e0da98000d0f4d6f0003000379400000000601e930000180000d06d5e517dd5f37cc0
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x366f06af000c3bc1afccbee6f0d7a01977cde1d8cbe8ef0d7a019f787a69c067807782633d23bc3cd8000006530232fb9be6fa4cf480003020000da94c08cf4e6f0f36
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 875786378217) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1787b37c8ef9be6e01de0dae6f01de178340018000), (unpackWindows 6 3 5 0xcbe80cf019667a40030000), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 875786378217) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 21789071457
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c400f13c3c40cf1f03f00cfc000c3c030003f3ccfc
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cfc33ceccf380f3f3c00803c2cc0f43f3dcfcf4f3c2
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 1325071457
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c02c3c4cf1f3c70fc30c703c00c303003f00f1
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffe303f0fe0ffbfc2cf08fc203fb3fe
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 2605071457
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3008cf1f3c703dc3f00f100c303003f30f1
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cffefff8ccfff083fe0f0b3c23f0b3fe
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 7725071457
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40fc03c4f3c00c30300cf3f3c
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fe30f7c020f08ffe
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 9005071457
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c40fc00c3030c0f30fc
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf4c3df3c403dc0f433d
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1571tll c1571tlr
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333cffe0ffb3fefff80fe3f0bfc20f0bc02330bcc2cf0b0fe
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 15405071457
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc020f08ffe30f4cf1f3c40fc00c303003c7c3d
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 23085071457
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff83c20ffbffe30f4cf1f3c40fc00c303003c7c02
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 14141071457
noncomputable def c1574tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff3f0fc0cff000fc000c3c030fc0f0f0fc
noncomputable def c1574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7f03d3c3f7f0f1fc0c400f13c3c4303d
noncomputable def c1574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1574tll c1574tlr
noncomputable def c1574trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff833fe3cff8f0fefc00803c2fc0fbf0fe
noncomputable def c1574trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3fffc3fc33ff3cffc0fff
noncomputable def c1574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1574trl c1574trr
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1574t⟩
theorem c1574tll_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tll.values = true := by
  decide +kernel
theorem c1574tlr_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tlr.values = true := by
  decide +kernel
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1574tll c1574tlr (by decide +kernel) c1574tll_closed c1574tlr_closed
theorem c1574trl_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574trl.values = true := by
  decide +kernel
theorem c1574trr_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574trr.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1574trl c1574trr (by decide +kernel) c1574trl_closed c1574trr_closed
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 15421071457
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f002fcff4f0020cff4f0fdfc3f4f3fd0c0f4f0f1fc3c400fc000c3c030003c7f03d
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fcf3fefcffbf0fefc0f8f0fe0cffbf0ff
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 16701071457
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf00200f0833fe003c4f0f1000c3c030003f0303d
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 20541071457
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f433fd3c3c40ff10c0f403fc03ff00ff0000c3c030003f000f1
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff3fff830ff0cffcf0fe0cff80fc23c00803c23c0f8f3fe
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 21821071457
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff43ffd00ff4303d0c3f433fd3c3c40ffc003c400fc000c3c03000ff00ff1
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff00ffcfffe0c3fc33ff3cff8f0fe0cff8f03e00f080fc20c3f83ffe
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 67479457
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff383cecf08fc2ff0b3ce
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 73879457
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x20f08cf1f3c4c3dc3f00f100c303003f30f1
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3ce3f3bfce033b0ce3f0bfc200383ce
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 86679457
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0cf0030cf0c33ce33cf403c2ccf3b303d3c3c4303d303f00030f00c000fc003c40f3d
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 89879457
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4fcf1f33f000f13c3c400fcf03f00f30000c3c030f3cc00cfc
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf3c3f3c3833ceccf38fc0200f0b3f3dcc0f43f3d030080f0e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 99479457
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033ffbffe0f08c3df0f43fe33c7cfc03c40fc00c303033f3cf1
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 105879457
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cffefffbcfef0f8cfe0ffbc02f3c4c3d03c4030c0c00fc33c43c2
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 131479457
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c40fc00c003cc0f30fc
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ff080cec33b3c2330bcc20f08fc2
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 134679457
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f1c3c403dc3f303100c303c03f0c31
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03033b0ce300cfc2f3083c2cf0bfc2
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 137879457
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80f1c3c4c3dc3f303100c303c03f0c31
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300380cec338fc2f3083c2cf0bfc2
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 150679457
noncomputable def c1588tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a2000163753d00009959fa20000a0753400002815fa20000a040000003281000d4ed2370003672e8dc000ddcba37353f0000894000000006022bf0000894000c000e2522b40000281
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27a9baf4ee9019b4ed3ba4066baf4ee901a3da77344cdd00ae9dd6ea6ebd3ba4068d3b9cb9000cebd1b14068e739cb90001dcbae6400053b4b9901a3dce72e4068de9dcd1
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108194713) c1588tll c1588tlr
noncomputable def c1588trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdda768da2bf000574601a2575e8b9ba98005f229ea60017c880035e9da360001da5cc0800000653020001975cc09ba980aebf99ea74ed3ba4d1580aebf99ea602bafe4d158005f22
noncomputable def c1588trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ba98005d3b019a575f54cd1580004033375da7693b53d769da4e9ea6000100f53d15d7a4e33757a7693800353b9746000d9ce5d1800377397463374575e93b53d5e9da4e
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3659043723078) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1901013454569) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3b4ede9da773dce739c95d7a768ebd3b97672e015c00140018000), (unpackWindows 11 3 5 0x1a9fa2bf6a7a33753d4dba980d1019a68ac0030000), c1588t⟩
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  decide +kernel
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108194713) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3659043723078) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1901013454569) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 157079457
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f3080f1c3c4c3dc3f303100c303c03f0c31
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03033b0cecf08fc2ff0bc03
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 163479457
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c703130c7c31f0f00fc00c303c30f30fc
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00c0fec3f8cfecf08fc2330bcc20f0bfc2
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 166679457
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c70fc00c303c03f3031
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8fc2f3083c2cf0bfc2
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 169879457
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc2f008cc2f3c70f133c4c3d30c70fcc0c703c00c303003f00f1
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc03cffbcfe0ff8ffec3fbc3e03fbfc2cf08fc230f8cfe
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 185879457
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c70fc00c303c03f3031
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8fc2f3083c2cf0bfc2
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 192279457
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0bc030f0b3c23f0b0f130f70fc00c00fc03c7002
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 256279457
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00ffc2cf08fc2000f0f130f70fc00c00fc03c43c2
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 387479457
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0c31f0c4c3c00c003cc0f00fc
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0ce3338fc230f43c2cf080ce
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 390679457
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f130f00fc00c003cc0f30fc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0ce3338c03cf08fc2c0f4c3d0f080ce
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 393879457
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c038ccecf080020f08fc2c3c7c3103c40fc00c0c3cc3f0c3d
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 403479457
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf10f3c400f1033f0f0310c3c40f3c0fcf0303c000c00f3000cf000fc
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c33ff0c3fce00f380fce3c00c3f3d00f08fff13cfc43ff10c0f430ce
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 406679457
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc40f31003c430f103cf000fc000c0303c00cf0f031
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c300f380fce3c00c03c20c0f4033d0330830ce
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 409879457
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff13f3c4f3f13c3c4f031003c40cf1003f0333c0fcf00f30000c003300c0f00cfc
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0cffc33c30c3fce3c00cfcc30c338030e03c380c020ccf43f3d00f0833ce
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 419479457
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00cc3d0f08cfe03f3c3100c0c3cf0f00f1
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 422679457
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc03f0f43c233fbc3103c7c3c00c0c3c03f0c3d
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 425879457
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7c3c00c303030f00fc
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 448279457
noncomputable def c1605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0bc0303c403003f0c3d
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  decide +kernel
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 515479457
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3c230383ce03c4cf100c303003f0c3d
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 518679457
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d30c40f1c3c70fc00c703c00c003c03f3031
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0330380cec338fc200383c2c308cc2cf0b00e
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 521879457
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc030f0b3c23f0b0f130f70fc00c00fc03c7002
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 531479457
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cf0e0f08c0e0338c3d3cc40f103f00300cc003c30c4f3d
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 534679457
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c433f100cc40f31003c400fc000c4033c000c0003c03cf03031
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00cf0030033803ce03f3803c20003800c2000f4303d03308300e
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 537879457
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f0800e3038c3d00c00fc03c4002
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 550679457
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0330fbc3e33f8c3df0f7c3100c00fc03c43c2
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 553879457
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcf130f40f100c303003f0cf1
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefffbcfe30fbc3e33f83fe
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 557079457
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403003f0c3d
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 563479457
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403003f0c3d
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 569879457
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e03f8c3d00c00fc03c43c2
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 4416279457
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0f0f0b3c23f0b0f130f70fc00c00fc03c7002
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 5696279457
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303f003300fc0330f43c200c00fc03c4003
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 12096279457
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000fc03003cc3d00c00fc03c43c2
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 14656279457
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0f0bc0303c4c3d00c3c3003f0cfd
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 18496279457
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0bc0303c403003f0c3d
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 21056279457
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0bc0303c403003f0c3d
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 22336279457
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f00cc3d00c00fc03c40fd
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 24896279457
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fc0c0033ff43c2f00cc3d3cf43fc00c00fc03c4cfd
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f0f0ffc3f0fc0ff
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 4544279457
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ffc2f0cf3c2c0083c23f08cfdc3c4c3dc3f0030f0c00fc03c7cfd
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 5824279457
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f130f40fd03f30fc00c0c30f0c00f1
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cfc33303cfc2f3f43c2cf0bfc2
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 9664279457
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccfdf3f43c203c4c3d00c3c3003f3c3d
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 12224279457
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cfcfd0f0bc3303f40f130f7c3000c0c3003f0cfd
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 14784279457
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0f0bc3303c4c3d00c3c3003f0cfd
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 18624279457
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0f0bc3303c4c3d00c3c3003f0cfd
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 21184279457
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffcfdf0f4cfd0f0bcfc03c40fc00c3c3033f0c3d
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 22464279457
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0f0bc3303c4c3d00c3c3003f0cfd
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 25024279457
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f130f7c3d33f03fc00c3c3003f0ffc
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffff43c2f0cccff
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 771479457
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c40fc00c003cc0f30fc
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c338ccef33bfc20f0b3c23f080ce
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 774679457
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcce30cffc2cf08fc23338c3dc3c703df0c403003f30fc03c43c2
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 777879457
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef33bfc2cf08fc2c038002c3c4c3df0c403003f30fc03c43c2
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 790679457
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3333bf3d0f0bcce0cf4c3df0f7c3100c00fc03c4f3d
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 793879457
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ebde739cf17af602e73c5ebd9739cf1019f9e4177400072179d1019e5e41775ebd8005cf10000000ca0400372177cc7ad20000a0400a1790bb000000000600003000379400299e42ec0067800058d
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcf5e73cdc333d602f370ccf5973cdc333d79ce79b8cf580b9e6e33d65ce79b8cf58000483000c5e418f8067973c82e019f9cf20b8cf58005e2600010bccc08000720ca1a019e02f20b8003679063e
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce785cf005e67392e7202e790be7902f2000140018000), (unpackWindows 4 3 5 0x19e67ac0030000), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 803479457
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c233fbcfef0c40f100c3c3c03f0c3d
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 806679457
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c233fbcfe03c4c3d00c00fcf0c7c3d
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 809879457
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cf1f3c7c3100c303003f00f1
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfe0f0bc3e33f83fe
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 835479457
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff3bfc20f0b3c23f083ce
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 841879457
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2f008cf1f3c4c3dc3f00f100c303003f30f1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0cc3cecf38fce00380cecf08fc2ff0b0ce
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 851479457
noncomputable def c1644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c03cf03f3c3fcf0f33c000c3c03003cc3f33c
noncomputable def c1644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1ff3c433f13cfc7f0f1033f000f13c3c40cf1
noncomputable def c1644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1644tll c1644tlr
noncomputable def c1644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce00f0bf0ceff3383f3d3ffc7fff10c0f7f002
noncomputable def c1644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf0333cfccffcefcf380fce0ff3bffce
noncomputable def c1644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1644trl c1644trr
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1644t⟩
theorem c1644tll_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tll.values = true := by
  decide +kernel
theorem c1644tlr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tlr.values = true := by
  decide +kernel
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1644tll c1644tlr (by decide +kernel) c1644tll_closed c1644tlr_closed
theorem c1644trl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trl.values = true := by
  decide +kernel
theorem c1644trr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trr.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1644trl c1644trr (by decide +kernel) c1644trl_closed c1644trr_closed
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 854679457
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3d03cf43f3d3ccf7f03d0ccf7f33d0c0f4f0f1fc3c400fc000c3c030003c4f03d
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f33c3ccf033fc0cff0f33cf3bf0ce0cf3bf00efc00803c23c33bf3ce
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 857879457
noncomputable def c1646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32815ef0000df3000372177cc5ef1c85df3000a4f90bb0000000006016930000180000c000de517ba4f90bb0
noncomputable def c1646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x42f3302de1f3e41775eb4800030200000194c09ebdf2179d1de1e0001635eb480039990001c85e744067cf905dd
noncomputable def c1646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783071117) c1646tll c1646tlr
noncomputable def c1646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ebdf20ca62de1f79f20b80034f9063e5ef13e418fb7878e7c82e33d601cf89b0f58073e26019e39f20b8067de7c82e
noncomputable def c1646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30f5de7cdc333d639f370f0f58e7cdc333d779f370ccf58000483c3d70bcf9b9ebd8073c727af70bcf1cb0f58000483
noncomputable def c1646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890604830318) c1646trl c1646trr
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119589402) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbcf839f390bc2f300e73e400018000), (unpackWindows 9 3 5 0x3d7b5ef1bc3c067e1eb33d6f5a40030000), c1646t⟩
theorem c1646tll_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tll.values = true := by
  decide +kernel
theorem c1646tlr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tlr.values = true := by
  decide +kernel
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783071117) c1646tll c1646tlr (by decide +kernel) c1646tll_closed c1646tlr_closed
theorem c1646trl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646trl.values = true := by
  decide +kernel
theorem c1646trr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646trr.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890604830318) c1646trl c1646trr (by decide +kernel) c1646trl_closed c1646trr_closed
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119589402) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 867479457
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefff83c2f0f7c020ffbcf103c4cf133f0030c0c00fcf3f0c3d
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 873879457
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc02f3c4c3d03c4030c0c00fc33c43c2
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 896279457
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0bc3303c403003f0c3d
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 1024279457
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f7c3d0f0bcfc00c00fc33f00f1
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 4928279457
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fff0bc33cf0b0020f08fc233f70f130f70fc00c00fc03c7cfd
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 10048279457
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3c2f0ccc3d00c00fc03c4cfd
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 12608279457
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c033f0cc00f30f4cfd00c00fc03c43c2
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 15168279457
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0f0bc3303c4c3d00c3c3003f0cfd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 19008279457
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43c2f0ccc3d00c00fc03c4cfd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 21568279457
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f33f7cfd0f080f130f4cfc00c00fcf3f3c3d
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 22848279457
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3c2f0ccc3d00c00fc03c4cfd
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 25408279457
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c00fc0ff03f1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 1155479457
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf0ce3338fc20f0b3c2033b0f130c40f103f003000f303cc3f0c3d
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 1158679457
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccce30cc0cecf08fc2c338c3d00f703d03c403003f30fcc3c43c2
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 1161879457
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef0ccfc20f0b3c2c03b0f130f70fc00c00fc03c4002
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 1171479457
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf10cfc400f10c3c40cf103cf000fc000c00f3000cf00cfc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc3fce3c0ccf3f30c33803ce0c0f43f3d00f080fce
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 1174679457
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cc0fce3c0cc30ce0330803c200f38303d0cfc43ff103cc4003003cf000fc003c4033d
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 1177879457
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3d030080cf10c0f4333d003f00cfc000c0033003cc000f1
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f30cf383fce00c380f0e0c338f033
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 1187479457
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c233fbcfef0c40f100c3c3c03f0c3d
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 1190679457
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f08cfef3f8c3d00c00fc03c7c3d
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 1193879457
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc02f3c4c3d03c4030c0c00fc33c43c2
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 3776279457
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33cc33cf08fc2f0ccc3d00f703d03c403003f30fcc3c43c2
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 6336279457
noncomputable def c1669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f130f43fc00c00fcc3f33fc
noncomputable def c1669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033f0cffc20f0b3c23f08033
noncomputable def c1669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1669tll c1669tlr
noncomputable def c1669trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff3003f3f333cfcf30fccff3
noncomputable def c1669trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1669trl c1669trr
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1669t⟩
theorem c1669tll_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tll.values = true := by
  decide +kernel
theorem c1669tlr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tlr.values = true := by
  decide +kernel
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1669tll c1669tlr (by decide +kernel) c1669tll_closed c1669tlr_closed
theorem c1669trl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669trl.values = true := by
  decide +kernel
theorem c1669trr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669trr.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1669trl c1669trr (by decide +kernel) c1669trl_closed c1669trr_closed
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 12736279457
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3303cc0333ff43c2f0ccc3d3cf43fc00c00fc03c4cfd
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00f0fcfff3303cf0f
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 16576279457
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0f0bc3333fcc3d00c00fc03c7c3d
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 19136279457
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcc3d00c00fc03c43c2
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 21696279457
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c00fc33f03fc
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc3c2f0f4cfdf3f7c33
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 22976279457
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3c2f0ccc3d00c00fc03c43fd
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 25536279457
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc3c233f4ffd03c403003f03fc30f7c33
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 295457
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xc3d0f0803003f00f1
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 303457
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd0f080fd33f43fd03c43f100c00fc0ff0c3d
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 3853111457
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c20338c3d00c00fc03c4002
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 861111457
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30b0f130f4cc2c3f0c3100c303c03f00f1
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc0cecf08fc2ff0b0ce
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 3885111457
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe303cfc20f0b3c203fb0f130f70fc00c00fc03c7002
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 2688319457
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c2030c03d00c00fc03c4c3d
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 2944319457
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c33d3cf43c203c403d00c033003f0c3d
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 3072319457
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c43f100f40fc00c00f00fc03fc
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf030c3c3033c30233f43fd3ff43c2
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 3136319457
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf0f080030c0cc3d0cf40f100c00fc00f4f3d
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 3328319457
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c203cc03d00c00fc03c4c3d
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 3584319457
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43f100f43fc00c03f003f00f1
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3c233f43fd3ff40f3
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 3648319457
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033c3c20ff4ffd03cc0fd00f4c3d03c403003f03fc0fc4cfd
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 3712319457
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c203cc03d00c00fc03c4c3d
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 3776319457
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fcc0cf0f083fd3ff40f303f403d30f43fc00c00fc03c4cfd
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 5184319457
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d00c00fc03c43c2
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 5312319457
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08003003cc3d00c00fc03c4002
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 5376319457
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d00c00fc03c43c2
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 5504319457
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d00c00fc03c43c2
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 5632319457
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08003003cc3d00c00fc03c4002
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 5696319457
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d00c00fc03c43c2
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 5824319457
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0f0bc3dc3c4c3d03f4cfcf3f00fc00c0c30c3f00f1
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf003f00fc33f3f33fcc0333f0bfc20fcfff3
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 6016319457
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33f0cc00f30f43c200c00fc03c4033
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 6144319457
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00ccffd0f0800f30f40f10fc40fc00c00f00ff0cfd
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 6208319457
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003cc3d00c00fc03c43c2
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 6336319457
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcc03303cc00f3ff4c3d33f43fc00c00fc03c43c2
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 7680319457
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3d0f080f100c033003f0c3d
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 9001919457
noncomputable def c1702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fc0cf333cc3f33f000f333000c3030c3c303c
noncomputable def c1702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3d33f7ff1f3c4ff130f40f1c3c4f310cc7331fcc4cf1
noncomputable def c1702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1702tll c1702tlr
noncomputable def c1702trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e3cfbfc2cf08fc230f8cc2f3080c2f00bf02c3083c2
noncomputable def c1702trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cffff80cfc33c3fecff8cfe03fb0fef3f8ffe
noncomputable def c1702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1702trl c1702trr
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1702t⟩
theorem c1702tll_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tll.values = true := by
  decide +kernel
theorem c1702tlr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tlr.values = true := by
  decide +kernel
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1702tll c1702tlr (by decide +kernel) c1702tll_closed c1702tlr_closed
theorem c1702trl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702trl.values = true := by
  decide +kernel
theorem c1702trr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702trr.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1702trl c1702trr (by decide +kernel) c1702trl_closed c1702trr_closed
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 10240319457
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c08cfd3ff43c20fc43fc03c43f000c00f003f0c3d
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 11584319457
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f08cfd3ff43030fc43fc03c43f000c00f003f0c3d
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 11648319457
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0830303c403003f0c3d
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 11776319457
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c303030c00f30f43c200c00fc03c4003
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 11904319457
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20c0cc3d00c00fc03c4f3d
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 12032319457
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0020f0830303c4c3d00c033003f0f3d
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 12096319457
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080030c0cc3d00c00fc03c4f3d
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 12224319457
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f4ffc03c7c3d33f0ff003f0f3000c0c3033c03fc
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c3f30c3cccf00cfffd0f083fd33f7cfd3ff4333
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 12416319457
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03c0cf003c33333ccc0f30cc3c200cc0f100c00fc30f7c33
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 12544319457
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f08cfd3ff433330f40f10fc40fc00c00f00ff0f3d
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 12608319457
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20cccc3d00c00fc03c4f3d
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 12736319457
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf03cc3c20ccc3f333f4c3d3cf43fc00c00fc03c4ffd
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 14099519457
noncomputable def c1715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfcf0f033c00c033030f0f3c
noncomputable def c1715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7f313ff3ffcf0c40f1
noncomputable def c1715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1715tll c1715tlr
noncomputable def c1715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3ff7ffd0f08cfdf0f4f3dfcf7cfd
noncomputable def c1715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f38fceff38cff
noncomputable def c1715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1715trl c1715trr
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715tll_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tll.values = true := by
  decide +kernel
theorem c1715tlr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tlr.values = true := by
  decide +kernel
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1715tll c1715tlr (by decide +kernel) c1715tll_closed c1715tlr_closed
theorem c1715trl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trl.values = true := by
  decide +kernel
theorem c1715trr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trr.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1715trl c1715trr (by decide +kernel) c1715trl_closed c1715trr_closed
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 14125119457
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3fbc3ff3f43c233f80ff
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 14131519457
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4c3d3ff3ffcf0c4cfcf3f3c3c00c0c3c03f03fc
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33fbcfe33f7cfd0f080ff
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 14141119457
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f3c3103c40fc00c0c3cf0f0cfc
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f08cfef3f8cff
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 15360319457
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff03c403003f0c3d
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
