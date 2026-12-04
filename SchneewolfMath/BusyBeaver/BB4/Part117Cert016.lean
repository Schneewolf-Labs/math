import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c1830M : Machine 4 := unpackMachine4 8997569597
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d03043c13ff0f3c33f03013fc0cf00fc0f3000c0c3003c0c3c
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cc0f3c3cccf03f803e0cf80f203f43fd0fc83fe
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 11683329597
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c0c0cf03f80fd00f83fe0304cfc3ff03f000c0c3030f03c1
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 12323329597
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbc7add9c000006b5add9c00000eb5add9c000008f5add9c04fcf0000048c00000000001800008b000001809cfcf000001800000000077890
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x27300009f6104e7e00003bbd0001300ef1ecd0000000ef12010008b00003adc00273000778f800000000032010000400003bad
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 501472716) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4000775c6000040000058e04e7e000007a600007bc7ad6ed000076b5ad6ed00007eb5ad6ed000078f5ad6ed000071de3d6ed
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x13001389fb0000400075c2f0027e00009c3f00000bc7bb383000006b5bb38300000eb5bb383000008f5bb3830000000eb8993
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2740189149142) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 81604861793) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x1de3d000770007500ef1bc7ad8f5adeb5ad6b5ad000090000300000), (unpackWindows 6 4 5 0x4e7e0027e00273000130000400000), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 501472716) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2740189149142) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 81604861793) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 15651329597
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c130f00fc00c0c300fc0cfc
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff83c303fc03e03f4cfd3ff40fe
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 16291329597
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d3ff00c10f040fc33f03f000c0c3030f03fc
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fc03e03f8ffd33f7cfdfff43fe
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 16675329597
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fcfc0f030fc3c3f003f0000c03030fc0c0f03c
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03e3c3f7f0fd000f80fc13cff3f3fc0030400fd
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3cffbf3fe0c3fc03fe0c3f8f0fefc3f833fe
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 18403329597
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc03fffc00c003e00ff8f03f3c0f400c103f0403f0000c030300c3f000fd
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 18467329597
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03efc3f4003e003f400c103f04f0fd3cff030fc0cff3f030000c0303000fc3f3fc
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0ffffc3fc30ff3c3fcf03f00ffbf003fc0fc03ff
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 23077409597
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f07cfc3ff3ffc30f3c3c00c0c300fc0cfc
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff33f83fe0fc803e03f8ffe
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 99977257
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fec3f800203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 163977257
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c0c303033001
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3f80023f040fdc3f403e
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 227977257
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fec3f800203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 291977257
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fec3f800203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 419977257
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c13304c0c00c303030c3001
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f80fec3f80023f040fdc3f403e
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 483977257
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c0c303033001
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3f80023f040fdc3f403e
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 547977257
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030300c1
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fb00203f70fd000803e
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 739977257
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0fec3f800203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 803977257
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c0c303030c01
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb00203f70fd000803e
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 867977257
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030300c1
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0fe00cc03ec3f400230080fe
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 931977257
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030300c1
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3f803330cc03e03f70fd00080fe
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 1059977257
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c0c3003c0c0c
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3f80023f040fdc3f403e
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 1123977257
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0fec3f800203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 292777257
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030300c1
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0fe000c03e03f70fd00080fe
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 932777257
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c0040c100c0c3030330c1
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc0fec3f400200fb0fe
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 101577257
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c13304c0c00c303030c3001
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0f80fec3f80323f040fdc3f403e
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 165577257
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0fec3f803203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 229577257
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030300c1
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fb03203f70fd00c803e
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 293577257
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030300c1
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c0fec3f403200fb0fe
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 421577257
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10007001030700c00c0c300030c0c
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f80fec3fb0fdcf04fc103f4032
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 485577257
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c1c0040c100c0c3030330c1
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0f80fec3f8032c0f40fdc3f403e
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 549577257
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030300c1
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3f803e03f70fd00cb03e
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 741577257
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f04cc103070c10f04ccc3f33c3000c0c303033001
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fec0f80fe0ffb3fd00c8cfd03f70fd0ff403e
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 805577257
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c0c303033c01
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f80fec3f8032ff040fdc3f7032
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 869577257
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030300c1
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe30cfc3203f70fd00c803e
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 933577257
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030300c1
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30cc03e03f70fd00c80fe
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 1061577257
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3040cc00c0c3030330cc
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f80fec3fb0fd3f0403d03f4032
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 1125577257
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f803203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 1189577257
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f803203f70fd00fb3c1c3043c1c00403030c0c0c0304fc1
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 99977277
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fb0fec0080fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 163977277
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0400100c0c3030300c1
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fb00203f70fd000803e
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 227977277
noncomputable def c1870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fec3fb002c3f400200f8fc10f073c1030403030c0c0cc3040fd
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1870t⟩
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  decide +kernel
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 291977277
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fb0fec0080fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 419977277
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0c00c303030c00c1
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3f803e03f70fdc00b03e
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 483977277
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c303033001
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fb00203f70fd000803e
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 547977277
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fec3fb002c3f400200f8fc10f073c1030403030c0c0cc3040fd
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 739977277
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303fb0fec0080fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 803977277
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0fec3fb00203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 867977277
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0fe00cc03ec3f700230080fe
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 931977277
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030330c1
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc0fec3f700200fb0fe
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 1059977277
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070f000c0c3003c0c0c
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb0023f040fdc3f403e
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 1123977277
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303fb0fec0080fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 292777277
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c0fec3f700200fb0fe
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 548777277
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f00200f80fe03043c100c0c3030300fd
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 932777277
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf00200f80fe03043c100c0c3030300fd
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 1188777277
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf00200f80fe03043c100c0c3030300fd
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 101577277
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0c00c303030c00c1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3f803e03f70fdc0cb03e
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 165577277
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030300c1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fb03203f70fd00c803e
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 229577277
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0303fb0fec0c80fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 293577277
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c0fec3f703200fb0fe
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 421577277
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700c00c0c300030c0c
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fb03203f70fd00c803e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 485577277
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c0c3030330c1
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0f80fec3fb032c0f40fdc3f403e
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 549577277
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0fec3f803ec3f7032c0f8fc10f073c1030403030c0c0cc3040fd
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 741577277
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04ccc3f33c3000c0c3030300c1
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe30cc0fec3f83fec0c803e33f43fdcff703e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 805577277
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030300c1
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032ff040fdc3f403e
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 869577277
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030330c1
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30cc03ec3f7032f0c80fe
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 933577277
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30cc03e03f70fdc0c80fe
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 1061577277
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040cc00c0c3030330cc
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f040fdc3f403e
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 1125577277
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c80fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 1189577277
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c80fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 550377277
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc103f43c103070c1cf04c0c3330cf000c0c303fc0fcc
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8cc303fb0fe0ffb03e0cfb0320ff73fd00fb33e
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 1190377277
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04ccc00c0c3030300c1
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3f83fecffb03ec3f703200f80fe
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 99337297
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb00300f80fdc3f40fecf070c10f04c0c00c0c300304fc1
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 163497297
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f800203f70fd00fb3c1c3043c1000403030c0c0c0304fc1
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 163657297
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f800203f70fd00fb3c1c3043c1000403030c0c0c0304fc1
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 163817297
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f800203f70fd00fb3c1c3043c1000403030c0c0c0304fc1
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 163977297
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0400100c0c3030300c1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0fe000c03e03f70fd00080fe
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 164297297
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c13304c0c00c303030c0001
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c0f80fec3f80023f040fdc3f403e
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 164457297
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c0c303033001
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f80023f040fdc3f403e
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 164617297
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0400100c0c3030300c1
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c0f80fec3f8c02c3f4002c00803e
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 164777297
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0400100c0c3030300c1
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0fe000c03e03f70fd00080fe
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 165097297
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f803203f70fd00fb3c1c3043c1000403030c0c0c0304fc1
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 165257297
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c303030c01
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fb03203f70fd00c803e
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 165417297
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0400100c0c3030300c1
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3f8c3203f70fd00cbc32
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 165577297
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c303033001
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0fec00c03e03f70fd00c80fe
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 165897297
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100040c1c3070f000c0c3003c0c0c
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f80323f040fdc3f403e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 166057297
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f803203f70fd00fb3c1c3043c1000403030c0c0c0304fc1
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 166377297
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0400100c0c3030300c1
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c3fb003030c03e03f70fd00c80fe
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 227497297
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303fb0fe00080fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 227657297
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f800203f70fd00fb3c1c3043c1000403030c0c0c0304fc1
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 227817297
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303fb0fe00080fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 227977297
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0fe000c03ec3f400203f8fc10f073c1030403030c0c0cc3040fd
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 228297297
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0c00c303030c00c1
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f803e03f70fd000b03e
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 228457297
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c0c303033001
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f80023f040fdc3f403e
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 228617297
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f073c13f040c100c0c3030330c1
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f803e000b002300b03e
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 228777297
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0fe000c03ec3f400203f8fc10f073c1030403030c0c0cc3040fd
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 229097297
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303fb0fe00c80fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 229257297
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c0c3030300c1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fb03203f70fd00c803e
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 229417297
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030330c1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fbc32c3f403230c803e
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 229577297
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0fec00c03ec3f4032c0c80fe
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 229897297
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070f000c0c3003c0c0c
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f80323f040fdc3f403e
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 230057297
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303fb0fe00c80fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 230377297
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030c0fec3f403200fb0fe
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 291337297
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3f800300f80fdc3f40fecf070c10f04c0c00c0c300304fc1
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 419337297
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303f403e03f80c100c0c3030303c1
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 483497297
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3fb00203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 483657297
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c303030c01
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fb00203f70fd000803e
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 483817297
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c0c3030300c1
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fb00203f70fd000803e
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 483977297
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1000700100c0c303030c01
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303fb0fe000f00203f70fd000803e
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 484297297
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0fdc00803e30040c100c0c3030303c1
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 484457297
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0fdc00803e30040c100c0c3030303c1
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 484617297
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb003c008c0200f80c10f04c0c00c0c3030040fd
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 484777297
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300c03e03f700203f80c10f04c0c00c0c30300403d
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 485097297
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3fb03203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 485257297
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3fb03203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 485417297
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c13007c0100c0c3030300c1
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3f8c3203f70fdc0cbc32
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 485577297
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c100c0c3030330c1
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0fec3fb003c0c803ec0f40fdc3f703e
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 486057297
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0100c0c3030300c1
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f803e03f70fdc0cb03e
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 547497297
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0c00c303030c00c1
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f803e03f70fd300b03e
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 547657297
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c303033001
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8c0203f70fd000803e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 547817297
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8c02c3f4002c00803e
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 547977297
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0200f80fe03043c100c0c3030300fd
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 548297297
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c03e0008c0203f80c10f0400c00c0c3030300fd
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 548457297
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0fd300803e03043c100c0c30303003d
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 548617297
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0200f80fe03043c100c0c3030300fd
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 549257297
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c13007c0100c0c3030300c1
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3f8c3203f70fdc0cbc32
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 549417297
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00cc32f0c803e03043c100c0c3030300fd
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 550057297
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3200f80fe03043c100c0c3030300fd
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 550217297
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3200f80fe03043c100c0c3030300fd
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 739337297
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb03300f80fdc3f40fecf070c10f04c0c00c0c300304fc1
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 803497297
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3fb00203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 803657297
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c303030c01
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fb00203f70fd000803e
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 803817297
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c0c3030300c1
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fb00203f70fd000803e
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 803977297
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c0c3030300c1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0fe00cc03e03f70fdc0080fe
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 804297297
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3fb00203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 804457297
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3fb00203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 804617297
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c0c3030300c1
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f803ec3f7002300b03e
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 804777297
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c13007c0100c0c3030300c1
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3fb03330cc03e03f70fdc0080fe
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 805097297
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3fb03203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 805257297
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3fb03203f70fd00fb3c1c3043c1300403030c0c0c0304fc1
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 805417297
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c0c3030300c1
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3f8c3203f70fdc0cbc32
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 805577297
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c0c303033c01
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303fb0fec0cf032ff040fdc3f403e
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 806057297
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0100c0c3030300c1
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f803e03f70fdc0cb03e
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 867497297
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0c00c303030c00c1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f803e03f70fd300b03e
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 867657297
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c303033001
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f8c0203f70fd000803e
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 867817297
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f8c02c3f4002c00803e
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 867977297
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe30080fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 868297297
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700c00c0c300030c0c
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0fe00cc03e03f70fd30080fe
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 868457297
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c0c3030330c1
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c0f80fec3f8c02c0f40fdc3f403e
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 868617297
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f803ec3f4c02c0f8fc10f073c1030403030c0c0cc3040fd
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 869257297
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c0c303033c01
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3fb032ff040fdc3f4c32
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 869417297
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fbc3203f70fd30c803e
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 869577297
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030330c1
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fec0cc03ec3f4c32f0c80fe
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 870057297
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe30c80fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 870217297
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe30c80fdc3f403ecf070c10f04c0c00c0c300304fc1
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 931337297
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cc0fe03f70fd00fb0fe
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1123337297
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f803e03f70fdc0fb3c133043c1030403030c0c0cc304fc1
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1187497297
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c030c0c00c0c3000300c1
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303fb0fe00cccc2c3f40c2c30803e
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 1187657297
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c0c3030330c1
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f803e03f70fd330b03e
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 1187817297
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f803ec3f4cc2c0f8fc10f073c1030403030c0c0cc3040fd
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 1189097297
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb03333cbcf200f80c10f04c0c00c0c30f0300fd
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 3811337297
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30f3c03e03fb03303043c100c0c3030300fd
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 5091337297
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30f3c03e03fb03303043c100c0c3030300fd
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 17891337297
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf83c103f7c0c00c0c3030300c1
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf333fbcfec0cfcf3
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 2595497397
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe003c0fd000803e00040c100c0c3030303c1
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 3875497397
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00200f80fe03043c100c0c3030300fd
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 8995497397
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe003c0fd000803e00040c100c0c3030303c1
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 15395497397
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c0c3030300c1
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe00fc03e03f70fdc0080fe
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 16675497397
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0c00c303030c00c1
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03fb0fe00fc03e03f70fd300b03e
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 99977457
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fb002ff040fdc3f403e
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 163977457
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c3030f3c01
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f80fec3f8002ff040fdc3f7002
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 227977457
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fb00203f70fd000803e
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 291977457
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fb002ff040fdc3f403e
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 419977457
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc130f3c0100c303030c00c1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03e03fb0fec3f70023f07fc103f403e
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 483977457
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1000700100c0c3030f3c01
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f80fec3f8002ff040fdc3f7002
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 547977457
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fb00203f70fd000803e
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 739977457
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002ff040fdc3f403e
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 803977457
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c0c3030f3c01
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002ff040fdc3f403e
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 867977457
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303fb0fe00ccc0203f70fdc00803e
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 931977457
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3f803330cc03e03f70fdc0080fe
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 1059977457
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f0040c1c3070f000c0c3003c0c3c
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f80fec3fb0fd3f07fc103f7002
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 1123977457
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002ff040fdc3f403e
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 292777457
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1f0040c100c0c3030f30c1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300c0fec3f700200fb0fe
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 548777457
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd03043c1f0f4cfc3ff3c3000c0c3030f3c01
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fc3e03f83fec00803e0ff4ffdfff4c3e
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 932777457
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c00803e03f80c10f04c3c00c0c30f0040fd
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 1188777457
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f8c3303fb00200f8cfe0f07c010304c3c00c0c30f0f00fd
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 101577457
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc130f3c0100c303030c00c1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03e03fb0fec3f70323f07fc103f403e
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 165577457
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c0c3030f3c01
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f80fec3f8032ff040fdc3f7032
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 229577457
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fb032ff040fdc3f403e
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 293577457
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f8003c00c03e03f70fdc0c80fe
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 421577457
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0103070c1c0f0c3c00c0c3000f0c01
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f80fec3fb0fd3f07fc103f7032
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 485577457
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f04cc1f3043c1f0040c100c0c3030f30c1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03e03fb0fec3f703200f703d03f403e
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 549577457
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3f803e03f70fdc0cb03e
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 741577457
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff07c3dcf070c10f04fc1f004cfc3ff3c3000c0c3030f00c1
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fefff73fd3ff7cfdc3f4cfd0ff7032
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 805577457
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032ff040fdc3f403e
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 869577457
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe30cfc3203f70fdc0c803e
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 933577457
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30cc03e03f70fdc0c80fe
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 1061577457
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103f30fc00c0c3030f3c01
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f80fec3fb0fdff04c3d03f7032
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 1125577457
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032ff040fdc3f403e
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 1189577457
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032ff040fdc3f403e
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 550377457
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0304ffcf0043c130f0ff0ffc0cf000c0c30f3c0cfc
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0fe3cfbf3e0ffb03200f8ffdf3f43fdfff433e
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1190377457
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fdf0040c10f07cfc3ff0c3c00c0c3033f3ffc
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30ff8ffefffb03200f8ffdf3f43fdfff40fe
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 99977477
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3fbc0203f70fd00f8fc10f073c1030403030c0c3cc307fc1
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 163977477
noncomputable def c2032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0400100c0c3030f00c1
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303fb0fe000fc0203f70fd000803e
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 227977477
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0fe000c03ec3f4002f0080fe
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 291977477
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030f30c1
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0fe000c03e03f70fdf0080fe
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 419977477
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040fd3ff3ffc0307c3c33f3c3000c0c3030f3cfc
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00303fbcfe0ffbc0200f8ffdf3f43fdfff7c3e
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 483977477
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07c0103070c1000700100c0c3030f0c01
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c03e03fb0fe000b002ff040fdc3f7c02
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 547977477
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00cc02f00803e03043c100c0c3030f00fd
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 739977477
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3fbc0203f70fd00f8fc10f073c1030403030c0c3cc307fc1
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 803977477
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c0c3030f00c1
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303fb0fe00cfc0203f70fdc00803e
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 867977477
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030f30c1
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fbc0203f70fd300803e
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 931977477
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cc0fec3f7c0200fb0fe
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 1059977477
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffc33f3cfcfff3cf030f3c3000c0c3033c3c3c
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cfcfef0f80fe0ffbffdf0083fd33f7cfd3ff403e
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 1123977477
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c13307cc10f040c100c0c3030f30c1
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c0f80fec3fbc02ff040fdc3f403e
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 8996777477
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe303c0fdf00803e03043c100c0c3030f003d
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 10276777477
noncomputable def c2045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0200f80fe03043c100c0c3030f00fd
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  decide +kernel
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 23076777477
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0200f80fe03043c100c0c3030f00fd
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 101577477
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c130f00c100c303030c30c1
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0f80fec3fbc32ff040fdc3f403e
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 165577477
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030f00c1
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303fb0fe300fc3203f70fd00c803e
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 229577477
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0fe300c03ec3f7032f0c80fe
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 293577477
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00c0fec3f7c3200fb0fe
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 421577477
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef00c0fdf0c803ef0f00c100c0c3030f03c1
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 485577477
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40c13ff3ffc0f07c3c33f3c3000c0c3030f3cfc
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00fcfef0f80fe0ffbffdf0c83fd33f7cfd3ff403e
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
