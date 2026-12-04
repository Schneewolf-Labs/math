import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1534M : Machine 4 := unpackMachine4 524237217
noncomputable def c1534tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x155365e70000000032812d5479be7021551e6f9c0ad5479be700b5500079c08554001e70000280079a80000000060000031071805414001e702b5500079c0
noncomputable def c1534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x856b37ceaa6b5acdf3aa9016b37ceaa550acdf3aa92d6b37ceaa4b5a80f3aa9856a03ceaa405a80f3aa9000003cd856aa800f3aa9542a03ceaa6b5a80f3aa9
noncomputable def c1534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1534tll c1534tlr
noncomputable def c1534trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa079b2e8aaa800f37b28554000207ab55000081e01553622078002800050e000ac41d43aaa8000038201540000e0a0a8000038200013620e09505000081e
noncomputable def c1534trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb551e6c85e000079b100e15a9e6f54ead6a79bd53805acd9754e856a001d53ab5a800754eaaa0001d53950a800754e2d6a001d538b5a9e6f54e
noncomputable def c1534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977755510846) c1534trl c1534trr
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724515497) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b2e03ccf379e6c9b10c41c0038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c1534t⟩
theorem c1534tll_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tll.values = true := by
  decide +kernel
theorem c1534tlr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tlr.values = true := by
  decide +kernel
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1534tll c1534tlr (by decide +kernel) c1534tll_closed c1534tlr_closed
theorem c1534trl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534trl.values = true := by
  decide +kernel
theorem c1534trr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534trr.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977755510846) c1534trl c1534trr (by decide +kernel) c1534trl_closed c1534trr_closed
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724515497) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 588237217
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cc0ec3cb3f23c383cdc0c8ff000c0cf003c7332
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 716237217
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf03230380f100c0cf03fc03cd
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 780237217
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf333c33bf0cef003b0032300c8300efcfc433f13cfc430f0000c3c0f0003c403cd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 844237237
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038333c0c8cf23fc83cc03c400c00c0cf003303cd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 844237257
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff203c40cd00c0cf00f303cd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 844237277
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd000c8f3f100fc433f1fcfc430f003f30c0f0000c000f0f03c000f1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf380f330c338f0cefc33bc00e0c038000e300c833f23003800ce
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 844237337
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b3f2c3c8cf23fcb03203c43cd3fc00300cc0cf00f33332
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 844237357
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff20cc40f100c0cf00f303cd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 844237377
noncomputable def c1543tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca065750007ac8bdd4001eb20055562dac8000a001eaa25250007ac800000000600000470718000007ac7090b750007ac8
noncomputable def c1543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55000038295ee03d6ea6f7b80f5ba9000b16d6ea652b80f5ba9000003d5c5552900f5ba9016e03d6ea4b7b80f5ba9
noncomputable def c1543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101593729) c1543tll c1543tlr
noncomputable def c1543trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb751eb193695d4000247af75000091e015558e2478002c70750ebaa40000e080005638382000a000143a525000091e
noncomputable def c1543trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eae483bdee001d55805bd62d5562aa47ac5b88b7b8007556baa403d6519529000755694ae001d55a57b8007556
noncomputable def c1543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208965306) c1543trl c1543trr
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158e007a9eb1ac5b1c1c0038000), (unpackWindows 14 3 5 0x2f7bcaf72def295c05baa52baa57baa57516ea949402a80028000), c1543t⟩
theorem c1543tll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tll.values = true := by
  decide +kernel
theorem c1543tlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlr.values = true := by
  decide +kernel
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101593729) c1543tll c1543tlr (by decide +kernel) c1543tll_closed c1543tlr_closed
theorem c1543trl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trl.values = true := by
  decide +kernel
theorem c1543trr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trr.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208965306) c1543trl c1543trr (by decide +kernel) c1543trl_closed c1543trr_closed
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 844237397
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccf23fc8c0e03c43cd00c0cf00f33032
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 844237477
noncomputable def c1545tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfff0fffcf3ff30ffc33ff03ffccc3c3c0f00c3c300f0000c000f0303c00ffc
noncomputable def c1545tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f37c3cd00f34f3f1fcfc703cd0cfc4c3f1f0fc403f1003c700f1c0fc733f1
noncomputable def c1545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1545tll c1545tlr
noncomputable def c1545trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce3033bc00e0c03bc0cec0038f3f2fcfc833f2c00c8c032ccfc8c00e
noncomputable def c1545trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc3f3333ccfcf33cfccff3ce03ccf33cefc33833ce3cf3b0f33
noncomputable def c1545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1545trl c1545trr
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1545t⟩
theorem c1545tll_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tll.values = true := by
  decide +kernel
theorem c1545tlr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tlr.values = true := by
  decide +kernel
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1545tll c1545tlr (by decide +kernel) c1545tll_closed c1545tlr_closed
theorem c1545trl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545trl.values = true := by
  decide +kernel
theorem c1545trr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545trr.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1545trl c1545trr (by decide +kernel) c1545trl_closed c1545trr_closed
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 844237537
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55000038295ee03d6ea6f7b80f5ba9532403d6ea40004723281000003d5c5592b80f5ba9bdd4001eb219250007ac895d4001eb200001eb1ca4000000006000005639180000a001eaa00000003281
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1547ac59980001eae48395ee001d5594c9000755664ae001d55af7b8007556001203d62ea575000091ebdd40002478002d63950ebaa40000e08002800050e64940002478aa600f5946
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x563901ea7ac40038000), (unpackWindows 11 3 5 0x17bde57bb25753245532f754aea649402a80028000), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 844237557
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee03d6ea4055000038264ae03d6ea400000f57152b2403d6ea657b80f5ba90000000ca065750007ac8bdd4001eb200028007aa8000000006000001eb1ca46494001eb200005639281
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29eb166600007ab920e57b80075562b24001d55992b8007556bdee001d55af75000091e001203d62e9925000091ebaa40000e08002800050e95d4000247805600f5946
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 10 3 5 0x2f7bcaf764ae56480565eea95d4c9280028000), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 844237577
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x92a40000e0af7b80f5ba901540000e0992b80f5ba9000003d5c564c900f5ba995ee03d6ea4000000328195d4001eb22f750007ac8000a001eaa0000000018000011c9c6000001eb1ca46494001eb2000064e3281
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eae483bdee001d558aa91eb166664ae001d55952600f59469324001d55a57b8007556015558e647a575000091ebdd40002478002c72750e000158e4e08002800050e6494000247800480f58ba
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1c80f53d631c9c0038000), (unpackWindows 12 3 5 0xbdef2bdd92bc9922aa4a932f754aea649402a80028000), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 844237597
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540000e0a4a9000038295ee03d6ea52c900f5ba964ae03d6ea6f7b80f5ba90000000ca065750007ac8bdd4001eb200028007aa8000000006000001eb1ca46494001eb2000000f5715
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eae483000158e520ef7b800755664ae001d55a57b800755600127ac599800480f58ba025803d651a575000091e000a0001439925000091ebdd400024792c90007556
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 11 3 5 0x17bde57bb2574b2404b2f754aea649400240028000), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 3468237217
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf3c0cff03303ccc03cd300c800f1000c030f0f0034300e
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 11148237217
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33ccf33c383333fcf3f2c0cb0f203c403033c0ff00f34c0e
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 23948237217
noncomputable def c1552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f1f0fc403f1003c700f1c0fc7c0f00c3c300f0000c000f0303c330f0
noncomputable def c1552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038c00e000cb0032300cb03cd30f37f3f1ccfc4f3f100f37c3cd
noncomputable def c1552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1552tll c1552tlr
noncomputable def c1552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf380f330cf3b33ce3cf3b30ce3c33bc0ce0c038c0ce0c33bf0ce
noncomputable def c1552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffccfccf3f3fcfccff33ffccc3f3333ccfcf33cfccc33f3
noncomputable def c1552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c1552trl c1552trr
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1552t⟩
theorem c1552tll_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tll.values = true := by
  decide +kernel
theorem c1552tlr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tlr.values = true := by
  decide +kernel
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1552tll c1552tlr (by decide +kernel) c1552tll_closed c1552tlr_closed
theorem c1552trl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trl.values = true := by
  decide +kernel
theorem c1552trr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trr.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c1552trl c1552trr (by decide +kernel) c1552trl_closed c1552trr_closed
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 1036237217
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32818554001e702b5500079c0015479be76150500079c0000000006000004d89180000a001e6a0b5500079c0
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb37ceaa615a80f3aa9ad6a03ceaa550a80f3aa9000003cd856aa800f3aa9016a03ceaa4b5a80f3aa9
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51524225) c1553tll c1553tlr
noncomputable def c1553trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15479b2c9a155000081ead540002078002cd8950e82a00000e0aaa80000382000a0001439505000081e
noncomputable def c1553trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x79b120eb5a800754e016a79bd538b5a800754e2d5403ce0faaa8000754e542a001d53a15a800754e
noncomputable def c1553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733098227634) c1553trl c1553trr
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x799e6f3cd936240038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51524225) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553trl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trl.values = true := by
  decide +kernel
theorem c1553trr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trr.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733098227634) c1553trl c1553trr (by decide +kernel) c1553trl_closed c1553trr_closed
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 1100237217
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38333c3cb3f230383cdc0c8ff000c0cf003c7332
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 1164237217
noncomputable def c1555tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000938ca06b5500079c02aa079be762aa81e6f9d85414001e70155500079c0000000006000003127180000a001e6a215500079c0
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x555537ceb0615a80f3aa9ad6a03ceaa40554df3ac1aaaa03ceaa550a80f3aa92aa003ceaa6aa800f3aa92aaa03ceaa555a80f3aa9
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996885) c1555tll c1555tlr
noncomputable def c1555trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b55000081e01553626078002b12750e5414000207a155000081eaaa00000e080004d89382ad5537ceb04055000038282a00000e08002800050e
noncomputable def c1555trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x79b120eb5a800754e2aaa79bd53aaaa9e6f54e542a001d53955a800754e542c03cdec955500f383eaaa0001d53a15a800754e
noncomputable def c1555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732323826470) c1555trl c1555trr
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290641484481) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ccf379e6c9b12c49c0038000), (unpackWindows 15 3 5 0x15ad615aaab5542b5554aaad5502aa15aaa1552aaa541402a80028000), c1555t⟩
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tll.values = true := by
  decide +kernel
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996885) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555trl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trl.values = true := by
  decide +kernel
theorem c1555trr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trr.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732323826470) c1555trl c1555trr (by decide +kernel) c1555trl_closed c1555trr_closed
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290641484481) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 1228237217
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33c3b3f23038333ccc83cdc0c8ff000c0cf003c70f2
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 1292253297
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3fdc0c8c0e03c70f100c0cf033303fd
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 2572253297
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f303800fc0c83fdcff4c3203c4ccc00c40cc00c0cf0c3330f1
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 3852253297
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf033330f000c00f033c3ccc
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03f00e3038ccefff40320ff73fd3ff7032
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 8972253297
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f032f0c8c0e30c40f100c0cf033303fd
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 10252253297
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f333b00e303bcce30c8032c0c8ffd0ff73fdfff7c32
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 15372253297
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03fcff7032f0c80f1c3c4ccc00c0cf030c43fd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 16652253297
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f30cb3fdc0c8c0ec3c4ccc03c40cc00c0cf0c3303fd
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 20492253297
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03230380f100c0cf033303fd
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 21772253297
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303bc0efff43fd3ff703233c7ccc03c7cf000c0cf03333cf1
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 23052253297
noncomputable def c1566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc3fc3ff03333cf00fc30f000c00f033c33f0
noncomputable def c1566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4ff1ffc43fdc3c43f13f33fcc03c73f1
noncomputable def c1566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1566tll c1566tlr
noncomputable def c1566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380ceffc800ec0383f2cfc8cf200cb032f3c8ff2
noncomputable def c1566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffcf38fce333bcce0f3bfce
noncomputable def c1566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1566trl c1566trr
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tll_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tll.values = true := by
  decide +kernel
theorem c1566tlr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tlr.values = true := by
  decide +kernel
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1566tll c1566tlr (by decide +kernel) c1566tll_closed c1566tlr_closed
theorem c1566trl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trl.values = true := by
  decide +kernel
theorem c1566trr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trr.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1566trl c1566trr (by decide +kernel) c1566trl_closed c1566trr_closed
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 2572253397
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f03230380f100c0cf033303fd
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 7692253397
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3830fcfcb332c3c8c0e0ff4fcc03c4ff000c0cf03333032
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 10252253397
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x780074540000000ca06f7500edac82dd403b6b2157500edac801547466b215750007ac8bdd4001eb200028007aa80000000060000022071802dd4001eb22ea90007ac8
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdee76d6ea4002a335ba9baae76d6ea4b7b9db5ba955ee76d6ea557b80f5ba9bdee03d6ea6eab80f5ba9000003d5e5405b80f5ba92dee03d6ea405b9db5ba9
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68039297) c1569tll c1569tlr
noncomputable def c1569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa400024780551d1091e000a881d439575000091ebdd40002479529000038200007440e08055000038255d403d6f26f7500f5bc9baa40000e08002800050e
noncomputable def c1569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dd403a259800000e883f55ee03b555af7b80ed556016e746555957b8007556bdee001d55aeab8007556bdd4001e4d8aa900e8cc22dee001d558b7b80ed556
noncomputable def c1569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552290) c1569trl c1569trr
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787322198985) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7464e8800ed01d0881c0038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68039297) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569trl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trl.values = true := by
  decide +kernel
theorem c1569trr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trr.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552290) c1569trl c1569trr (by decide +kernel) c1569trl_closed c1569trr_closed
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787322198985) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 15372253397
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4ccc00c0cf0f3c3ccc
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc0e3ff7ffdc0cbc0e
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 20492253397
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500edae0bdd4001eb22ea90007ac8001e001d150b750007ac8000000006000001d11180000a001eaa15750007ac8
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7500f5bc955ee03d6ea6f7b80f5ba9000a76d6ea6eab80f5ba90000888ca0400000f5795016e03d6ea4b7b80f5ba9
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1571tll c1571tlr
noncomputable def c1571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea9000091e000a7445439575000091ebdd400024795290000382bdd403d6f240550000382baa40000e08002800050e
noncomputable def c1571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a22fef7b8007556016e03b5558b7b80075562dd4001e4d805500e8c46baae001d55957b8007556
noncomputable def c1571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365696162) c1571trl c1571trr
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516966345) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d1101da03a00038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571trl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trl.values = true := by
  decide +kernel
theorem c1571trr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trr.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365696162) c1571trl c1571trr (by decide +kernel) c1571trl_closed c1571trr_closed
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516966345) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 23052253397
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa403b6b82ea90007ac8001e001d150aa900edae055d4001eb22f750007ac8000000006000002227180000a001eaa0aa90007ac8
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15476d6f2405500f5bc955d403d6f26f7500f5bc9baae03d6ea557b80f5ba90001138ca0400000f57952aae03d6ea6f7b80f5ba9
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa40002478002a22750e55d4000247af75000091e54a40000e080001d11382bdd476d6f240550000382baa40000e08002800050e
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a22fef7b80075562aae03b555aeab80ed5562aae001d55aeab800755654b0001da8957500079362aa403a311957b8007556
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22847494430) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474547112905) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe8880ed01d0889c0038000), (unpackWindows 11 3 5 0x17bdd57bdd572aaf7548aa95eea55d402a80028000), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22847494430) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474547112905) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1292253497
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc0ef03bffd0ff4ffdc0c8cf1f3f00f1f3c0030c0c0cf033f3cf1
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 2572253497
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c40fc00c0cf0f3c30fc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c8c0e303fffd0ff73fd3ff7032
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 3852253497
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0f3ff7ffdc0cbcfc03c7cf000c0cf033f03fd
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 10252253497
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f03230380f100c0cf033f03fd
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 15372253497
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc3fc0c8ffdfff7c3203c7cfcf0c7cf000c0cf033f03fd
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 16652253497
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0ff0323ff7ffdf0cbcfc03c7cf000c0cf033f03fd
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 20492253497
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03230380f100c0cf033f03fd
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 23052253497
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf033f30f000c00f033c3cfc
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0ff00e3038ccefff40320ff73fd3ff7032
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 7692253597
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3038f0ec3cb032cccb3f203c4cfc3ff0cf000c03303fc03fd
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 10252253597
noncomputable def c1582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780074d4bdd4001eb215260007ac8015474e6b20b750007ac8000000006000002607180000a001eaa25750007ac8
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea900f5bb195ee03d6ea6f7b80f5ba9000a9cd6ea552b80f5ba90001038ca0400000f5795016e03d6ea4b7b80f5ba9
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1582tll c1582tlr
noncomputable def c1582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551d3091e95d4000247af75000091e54980002478002800050ebaa40000e0a4c90000382000074c0e08002a60750e
noncomputable def c1582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a60fc05b9d395562dd403a659a57b80075562aa403a730952b80075562dee001d55af7b8007556
noncomputable def c1582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552166) c1582trl c1582trr
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe9c9d3001d2981c0038000), (unpackWindows 13 3 5 0x5ef795ee5bdd52b80b7baa4a932f754aea2dd402a80028000), c1582t⟩
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tll.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlr.values = true := by
  decide +kernel
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582trl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trl.values = true := by
  decide +kernel
theorem c1582trr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trr.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552166) c1582trl c1582trr (by decide +kernel) c1582trl_closed c1582trr_closed
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 20492253597
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x562e03d6ea4aac00f5bb1bdee03d6ea40002623281000003d5e5717b80f5ba9001e001d3531750007ac85618001eb200028007aa8000000006000001d31180bdd4001eb200000003281
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158b8007556000003a62fef7b80075562ab0001d89805500e9c46c5ee001d55af75000091ec5d40002478002800050ebaa40000e0b0c90000382000a74c5439586000091e
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a6203a40038000), (unpackWindows 10 3 5 0xaac2b17c5ef7bdd58662eabdd402a80028000), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 23052253597
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382962e03d6ea552c00f5bb1bdee03d6ea400044e3281000003d5e5717b80f5ba9001e001d3531750007ac89618001eb200028007aa8000000006000002627180bdd4001eb200000003281
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x962e001d55800000e98bfbdee001d55952c00076262aa403a711b17b80075569618000247af75000091ec5d40002478002800050ec3240000e080001d31382000a989d4380551d3191e
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d3101d2989c0038000), (unpackWindows 11 3 5 0xa96258be2f7bdee554a58662eabdd402a80028000), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 1292261297
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c4ccc00c0cf0f3c3ccc
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0cbc323038ffdf3f43fdcff7ffd
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 14092261297
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c70f1f3c0ccc00c0c3033c3ccc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0ffffdc0cbc320ff73fdc3f4cfdf3f4ffd
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 1292261397
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ff1f0f73f1c3c43f13fc7c313333ccc33c003003c30f0f3c00f1
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff338c0e333830ff0c8032c0c8ffd0ff73fdfff700e
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 2572261397
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3d3333ccc00c0cf0f3c3c31
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc0cbc32cff4ffdfff4c0e
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 3852261397
noncomputable def c1589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfdcfc4ff103c70f10fc7ff1
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1589tll c1589tlr
noncomputable def c1589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30383f2cfc800ef0c80f2fff4032c0cb0f2
noncomputable def c1589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ffce0c3f30f0f3b3cec338ccef338fce
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1589t⟩
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tll.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tlr.values = true := by
  decide +kernel
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trl.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trr.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 7692261397
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1148000b9d000003e62540004b798950000000ca0629beddb7348a6e0000a040004a83281000b496f2a0008edd4924000a001f2a229b80077140000000060000052541800022775249229b9ddb734
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45203ba97c114bb6ea5f0154ea4b74937680eedd24ddaedbb7480003a92a47000a0001439372800038201540000e08008d25b4e58a6fb751b2400880074e50452ea4afb4002d25450e
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2378235201225) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1496f6ed9ddba4a9b750eea3a9276dc03b80038000), (unpackWindows 5 3 5 0x4537002208a40028000), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2378235201225) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 10252261397
noncomputable def c1591tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf0f33c03cf0c33c3f0f0033c0ccf0cc3c3c0f00c3c300f0000c000f0303c0f0f0
noncomputable def c1591tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c7fcf1003c7f0ccfc0c700f1fcfc3c3f03cfc303f0ff3c003f030fc0f0cc
noncomputable def c1591tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1591tlll c1591tllr
noncomputable def c1591tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff1cffc4fff1f3fc70ff133fc43ff1fcfc733f13cfc7c3f1c0fc4c3f10cfc40ff1
noncomputable def c1591tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff4c3fdff3f73cfd3f3f403fdfc3f730fd3c3f7f33dfc0f4f33d0c3f43cfd
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1591tlrl c1591tlrr
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1591tll c1591tlr
noncomputable def c1591trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332fc0c80332300c80032c00cbc0323fff43ffdcfff4f3fd0cff733fdfcff7fffd
noncomputable def c1591trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303b0c0e0c038c00ef003bf00ef33c80cf2c33cb00f2f0cc800f2f03cb000e
noncomputable def c1591trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1591trll c1591trlr
noncomputable def c1591trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc338f0cef033bf30e3033830ce30c3bfc0ec0c3b3c0ef30383c0e3f03bc30e
noncomputable def c1591trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf3cefcf3b330f0cf38fcceff3383cce3333bcccecf33b33ce
noncomputable def c1591trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1591trrl c1591trrr
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1591t⟩
theorem c1591tlll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlll.values = true := by
  decide +kernel
theorem c1591tllr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tllr.values = true := by
  decide +kernel
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1591tlll c1591tllr (by decide +kernel) c1591tlll_closed c1591tllr_closed
theorem c1591tlrl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlrl.values = true := by
  decide +kernel
theorem c1591tlrr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlrr.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1591tlrl c1591tlrr (by decide +kernel) c1591tlrl_closed c1591tlrr_closed
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trll.values = true := by
  decide +kernel
theorem c1591trlr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trlr.values = true := by
  decide +kernel
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1591trll c1591trlr (by decide +kernel) c1591trll_closed c1591trlr_closed
theorem c1591trrl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trrl.values = true := by
  decide +kernel
theorem c1591trrr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trrr.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1591trrl c1591trrr (by decide +kernel) c1591trrl_closed c1591trrr_closed
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 14092261397
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ccc00c0cf0f3c3ccc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f303833f3cff0320ff4ffdfff7c32
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 15372261397
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40f133c7cf13333ccc00c0cf0f3c3c31
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc0e0cfcf3fc0cbc320ff4ffdfff4c0e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 20492261397
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x229b80002810000000ca07aac00eddf8ef54001f783aac0007de00154eab77e00028007da82f54001f78229b8007714000000006000005655180002277564915d50007de0
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xef5403efb84bd51dbbee1000b56efaa4bd500fbee1575403efb84bde80fbea9577a03efaa405e80fbea9000003ee2541148000b9deaba03efaa7bde80fbea9
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78262913) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeab000030795d50007c36000b59554395d50000c1eef54000307baac000038256300000e093728000382ef5476efb8400880074ed01540000e08002800050e
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeacab1c11480eeadfef7a001d5bbaae80ed56e017aeab55bbaae800756e2f7a001d5bbaac00eef56563c001dae8aaf1dd56ca0154eacbd595de800756e
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813122280502) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500316942049) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xacaa7755d5900ee755a03b40038000), (unpackWindows 15 3 5 0x1def55de97bdeaba02f7aac45370023dea95d517aa015408a40028000), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78262913) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813122280502) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500316942049) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 21772261397
noncomputable def c1595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4fcc3333cccff30ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c1595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdfcf40fd33f7c3dffc4c3dcfc4cf1f3c43f13fc4f3d
noncomputable def c1595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1595tll c1595tlr
noncomputable def c1595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec03b3f2f3c83f2ffc80f2cccbf32f0cbffd00cb0320ccb0f2
noncomputable def c1595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfffcecf38fce0cffccec338ccefc3830ecc38f0e03383ce
noncomputable def c1595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1595trl c1595trr
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tll_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tll.values = true := by
  decide +kernel
theorem c1595tlr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tlr.values = true := by
  decide +kernel
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1595tll c1595tlr (by decide +kernel) c1595tll_closed c1595tlr_closed
theorem c1595trl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595trl.values = true := by
  decide +kernel
theorem c1595trr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595trr.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1595trl c1595trr (by decide +kernel) c1595trl_closed c1595trr_closed
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
