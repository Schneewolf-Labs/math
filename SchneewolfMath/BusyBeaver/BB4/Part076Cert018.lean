import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c1843M : Machine 4 := unpackMachine4 24798567447
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c33f333bff103c8fcefcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 25054567447
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfccceffc40f23f3bc31fcc4f3c0000c3c00c7cf1
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 25182567447
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fccce3038f0e3f3bff1fcc7cf100c400030f0f3cf0c40f2
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 25374567447
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f380f303cbcf1ffc4cce0cc4031f0c4c3c00003c03cf3f31
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 7720239447
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0fef0340f233f8c31f0c4c3c000003c00c4c0d
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 16680239447
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33fbc3203cbcfef037c313034c3c0003c0000c4c32
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 20520239447
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c310cc7f313cf00fc00000c030f0031
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcffe00fcc3ff3340f2f034f0dfc34cfe
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 7720319447
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1fcc4cf1f3c4f3c00c4c3c00003000cf3c31
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0ff8ffe333fffd03cbcfdfcf4cfd3ff4cfe
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 20520319447
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c310cc7f313cf03fc00003c030f0031
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffccfe3ff8cff3ff7ffdfcf4cfdf3f40f2
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 1067399447
noncomputable def c1852tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff00303c03f003fc03ff0033c03cf00f0c000003f000fc303f3c0
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30d03c37f00d0cc34f30d3cfc4fff1000c4f03103cc4f00d
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1852tll c1852tlr
noncomputable def c1852trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fefcffbf03e0c3fbf0fe003c80cf23fc37ff0dfc0c8f03e
noncomputable def c1852trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff3f3fccc3f3f0fcc0ff3303cfc0f33fffbfffef00cc03f3
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1852t⟩
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tll.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlr.values = true := by
  decide +kernel
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trl.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trr.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 1131399447
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf130340310003c0030f3c31
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfe03cbc3e33f83fe
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 1323439447
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c3c0003000f000031
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fe03c8c3ef0f8cfe
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 2603439447
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dc0c7c313037c3c0003c0030f0031
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303fc3e03c8cf2f3c8cfe
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 7723439447
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034c31f0c4c0d30f3c3c0003c0000f0031
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fe03c8c3ef0f8cfe
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 9003439447
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ea58b2d3ade296a514eb7800291d00018b50a040768000489000e2962cb56f88052d605be32d4b5800038002694000000004016f38000100000f8b51a500000002281
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x758052c3f01d72d4b0fc075cb167f63ade2962368eb7ea588da00012c5a87c07580007a6000e00256d8000004538201db2c5bb44eb7800038200016a14e08003e2dd5b6
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011442100549) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x352d0a5ad4b0296258b62d496a401480010000), (unpackWindows 4 3 5 0x3ade03ac0038000), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011442100549) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 15403439447
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c4c0df0340310003c0030f0c31
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 16683439447
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe03cbc3ef3f8c323037c0d00c4000f000c3cf0c7c32
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 20523439447
noncomputable def c1860tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f00c00003c00fc03cc0
noncomputable def c1860tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403103f0cfcf3f3c31
noncomputable def c1860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1860tll c1860tlr
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcffe33fbcfefffbc3e03cbcf2f0cbc0d3c37f0dfccbf3e
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1860t⟩
theorem c1860tll_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tll.values = true := by
  decide +kernel
theorem c1860tlr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tlr.values = true := by
  decide +kernel
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1860tll c1860tlr (by decide +kernel) c1860tll_closed c1860tlr_closed
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 23083439447
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c0df0340310003c0030f3c31
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 1323519447
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3df0cbc31c0c4c3130f4c3cf0f003c0003c00c0f0031
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf33fbcfec33fc3e03fbcf2c3c8cf230fb0fe
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 3883519447
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f230f7c3d30c8031c0c4c3c0003c00f0f3c31
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfe033f0cfc0fbc3e33cbcf200f8cfe
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 7723519447
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f4cf1f3c7c31fcf0031fcc433c30f3c3cfc00000f000300f300f3c
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cffef3f83fefffbf3ef3cbc3efcc8f3dfcf7c3203c8cfe
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 9003519447
noncomputable def c1865tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ade000aa77eb78002a9d0001acd8a0407680004899fe20001225f3f80028d47cffacda3900038002694000000004016f38000100000facd9a500000002281
noncomputable def c1865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfade0000e08000004538201db9d67b667f8e759ed93ade0000e0beb7eb36ccd01db5d67b65f3fdb3acad7cfe2aeb2b4003db3acad3adfacdb3367f8d759ed9
noncomputable def c1865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950774957) c1865tll c1865tlr
noncomputable def c1865trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5be60157fa96f9e6d9feafade2aea798eb7db3a9e6fadf6cea799f3f80095c67cffacf571800380095b601d60001e9a7f580007a6000facf56d8eb78aba9e6
noncomputable def c1865trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f9d759b7f5be79d66dfe7f58055d3f01d79b674fe7f5e6d9d3f00015d66c7c0006759b1f9fd75d65fd8075e7597f69fd79d65fd80758055d3f
noncomputable def c1865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31632758774) c1865trl c1865trr
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107762562) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5b3a15759d66bace6d9d66c01540010000), (unpackWindows 8 3 5 0x7cfeb7cfeb79d6f9fd603ac0038000), c1865t⟩
theorem c1865tll_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tll.values = true := by
  decide +kernel
theorem c1865tlr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tlr.values = true := by
  decide +kernel
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950774957) c1865tll c1865tlr (by decide +kernel) c1865tll_closed c1865tlr_closed
theorem c1865trl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trl.values = true := by
  decide +kernel
theorem c1865trr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trr.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31632758774) c1865trl c1865trr (by decide +kernel) c1865trl_closed c1865trr_closed
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107762562) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 10283519447
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf20c3cbf03dfc0c4f03dfc0cbf03c000c4303c00003f0003c0f0f031
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33ff0fe0c3f8f0fe0c33c333e3ccfbf03efc3c8f03e00cfbf33e
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 14123519447
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fccfe03cbc3ef3fbc3df0c4c3df0f0000f000c3c00c7c32
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 15403519447
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33f80f2f0fbcfef0f7c3130f4c3c0003c0000c7c32
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 16683519447
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fccfe30fbc3ef3fbc3230f7c3d00c4000f000c3cf0c40f2
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 20523519447
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf1ffc4c3df0c43313ff3ffc00c7f31
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2f0fbf3203cbcf23ff7ffdfcf4cfdf3f7c32
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff80ff33fbcfe3ff8cff
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 23083519447
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c3233f00310003c0030f3c31
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fef0f8cfef3f8ffe
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 3886695447
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe3c03fc032f00f4333d003c80cfc000c4f0c00000330000c0f0f031
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 9006639447
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03c8cfe003fc310000c3c00c4c0d
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 9006719447
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc40310000c3c3cf3c31
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f033cffe3cf40f233fbc0f
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 11950567447
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0ff0c40f20000c3c00c4cfe
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 12014567447
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0ff0c40f20000c3c00c4cfe
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 12590567447
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c4331fcc4f3c00000c030f0031
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3c00f33f8ffe00ccc0f
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 14126719447
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff3f80f233fbc3f30f4031f0c4c3c0003c00f0f3c3d
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 16686639447
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33fbc3203cbcfef037c313034c3c0003c0000c4c32
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 16686695447
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfef0c8c3df0f40f200c4cfcf3f0c3c0003c0003f3c31
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 16686703447
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7c310fc4c3d33f0ffc0003c0030f0031
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfefff7c32f3f43fd3ff40f2
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 20526639447
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1303433100c7c31fcc40fc33f0c3c00000c03cf0ffc
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcffcff30ffc3f3cfccfe3ffbccd3c37f0d03c803f
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 20526719447
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc7c3dfcc7c310cc7cf13ff0cfc0ff0c3c00003c03cf0031
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ff3ff80f233f8ffd33f7cfdfff7c3f
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 21806599447
noncomputable def c1884tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f13cfc430f13c3c403f10fff0003100000303c0cff0f031
noncomputable def c1884tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcd003c8f3cd03f343fcd3c33403cd0ffc4fff10c33433cd
noncomputable def c1884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1884tll c1884tlr
noncomputable def c1884trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03ffc03f3c0fc00ff03ff83ffe0c3f803fe0cff8c03f
noncomputable def c1884trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc0fff33fffcffff0ffc33ff3c3fc03ff30ffcf3ff
noncomputable def c1884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c1884trl c1884trr
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1884t⟩
theorem c1884tll_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tll.values = true := by
  decide +kernel
theorem c1884tlr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tlr.values = true := by
  decide +kernel
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1884tll c1884tlr (by decide +kernel) c1884tll_closed c1884tlr_closed
theorem c1884trl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884trl.values = true := by
  decide +kernel
theorem c1884trr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884trr.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c1884trl c1884trr (by decide +kernel) c1884trl_closed c1884trr_closed
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 24558567447
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff0fc3c330fc0ff33f80f203f80310000c3cf0c43fe
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 24750567447
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbf31f3c7ff13cf0031000030030f3c31
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3ff83c3f0fccff
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 24814567447
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbf31f3c7ff100c7c310000c3c3cf0331
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3ff83c3f0fccff
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 25198567447
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff80f233f80310000c3cf0c43f3
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 25390567447
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf13cf003100003c030f3c31
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f33f8ffe0fcccff
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1332999447
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313ff3ffc00c43fc0000c3cf0f33fc
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3c8cfef3fb0f23337ccd03c8cf2
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 2612999447
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313ff3ffc00c43fc0000c3cf0f33fc
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3c8cfef3fb0f23337ccd03c8cf2
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 9012999447
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c43313cf03fc00003c030f0031
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cffec03f30f03c80feffc4ccd3f34cfe
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 21812999447
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c310cc7f313cf03fc00003c030f0031
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcffec0ff33f03c8cfeffc4ccd3f343fe
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 23092999447
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccfef3f8cf2f3340f2f3cbc31fff00310ff000030f3c3c3ff0ccd
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 1333039447
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff0031f0c4c3c00000c00f00f3c
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccfe3ff8fcdf3c7ff133340f2
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 2613039447
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c7c0df0c4031c0c40f13ff3cfc0ff3c3c0000c3c33f3ffc
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03fcfe303c30fffc83f23fc8cf2f3340f2f3c8cfe
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 3893039447
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33340f233f80310000c3c0ff3c31
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 7733039447
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f33f8ffe3f37ff133340f2fcc4031f0c4f3c0000c3c0ff3cf1
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 9013039447
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f33f8ffe3f37ff133340f2fcc4031f0c4f3c0000c3c0ff3cf1
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 15413039447
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c310cc7f313cf03fc00003c030f0031
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33f83fe3ff8fcd3fc7ff133340f2
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 16693039447
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff0031f0c43fc0000c3cf0f0ffc
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfe03c8cf2f3cbcfe
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 20533039447
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c4f3c00000c030f03fc
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccfe3ff8fcdf3c7ff133340f2
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 23093039447
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33f8ffe3f37ff133340f2fcc4031f0c4f3c0000c3c0ff3cf1
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 1333079447
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c30fd003c830fe00ff0003100003c0000c0f0f031
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 2613079447
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ffc00c43fc0000c3cf0f0ffc
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8cf233f7cfd03cbcf2
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 7733079447
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f40f233f80310000c3c0ff3c31
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 15413079447
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0fc0f233f7cfd33fbffc00c43fc0000c3c3ff3c31
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 21813079447
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f40f233f80310000c3c0ff3c31
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 23093079447
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f40f233f80310000c3c0ff3c31
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 1333119447
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f31f0c403130c433103f033c3cf003c00003c030f03fc
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0ff80fe33f8ffe3ff4f3d33f7ff1f3c4ff130f40f2
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 3893119447
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4f3c00003c030f03fc
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f83fe3ff80f2ffc4cfd3ff40fe
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 7733119447
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8ffdffc4cfd03cbf3100c7c313cf00000c00c3c0ff3cf1
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 9013119447
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8ffdffc4cfd03cbf31f0c43310ff000030f0f3c00c7cf1
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 14133119447
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4ffcfff003133f3cfc0000c3cf0f03fc
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33fbcfe33f7cfd03c8cff
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 15413119447
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f40f233f80310000c3c0ff3c31
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 16693119447
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f40f233f80310000c3c0ff3c31
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 20533119447
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c4f3c00003c030f03fc
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8ffdf3c7ff133f40f2
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 23093119447
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1ffc433100c7c31fcc4cfc0ff0c3c00003c03cf0ffc
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcffe33f83fe33ffffd03cbcfdfcf4cfd3ff43f2
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 1336199447
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc031000c700313cff033fcccff3f3fc3c0f0303ccc0f0003c000030000c00f3f03c
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3433cdc0f37f0cd00f34c3cdf0fc703f130fc7f0310c0c4f03100fc4f0cd
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c1919tll c1919tlr
noncomputable def c1919trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcbcff203fc8f0f2fc3cb0ff20c3c8c0f2f03c800f23cf37f3cdc03cb30f2
noncomputable def c1919trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0033ff0fef003f00cfcc3fb00fe0c3fbfff2cffc8fff2003f8f0fe
noncomputable def c1919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1919trl c1919trr
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919trl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trl.values = true := by
  decide +kernel
theorem c1919trr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trr.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1919trl c1919trr (by decide +kernel) c1919trl_closed c1919trr_closed
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 7736199447
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80cf03cbff10f34cfefcc4031f0c4c3c00003003cf3cf1
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 9016199447
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80cf03cbff10f34cfefcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 14136199447
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f233fbc310000c3c00c43cd
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 20536199447
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fc0f2ffc43cd33fbf31f0c43313cf00000f00c3c00c7cf1
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 21816199447
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf34f3cd3ffc4f3f103fc4f0cd3c3c400313c0c433fc00000303c0fff003f1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03ff003ffc0fff0ffc33fe0fff80ff23ff3400f20c3fbc03f
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 120239447
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfe3ff83cdf3c7ff103c833100c7c3130f000003003c03cf3f31
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 440239447
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0c0c0f2ffc43cd33fbc31fcc4f3c0000c3c00c7cf1
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 504239447
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0c0c0f2ffc43cd33fbc31fcc4f3c0000c3c00c7cf1
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 568239447
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffe000c0f200343cd00c8cfe
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 632239447
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30333f83cd03c8ffef3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 760239447
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4f3c00c7c313300fc00000c003c00c3c
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f8ffe00cc3cdffc400d0c340f2
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 1080239447
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333f8ffe0f37cf1ffc40f20cc4031f0c4c3c00000c03cf3f31
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 1208239447
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ccc0f2ffc43cd33fbc31fcc4f3c0000c3c00c7cf1
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 1272239447
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f333f83cd03c8ffef3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 3896279447
noncomputable def c1934tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3eff55bd01de0001224000012db9d00011fd6e740000002281000000004000038002794000f1fd5e5000047f5281
noncomputable def c1934tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77ee3fcd53bf3bdeff24077823fcd501df18ff354efc837bfc93bf208eff24efcc63bfc93bf3b8eff24efcc77bfc9
noncomputable def c1934tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029852741577) c1934tlll c1934tllr
noncomputable def c1934tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17e00008a601d7bdc7fc400000453820001fa94e080758371ff1002e08c7fc400bc631ff1002fb8c7fc4075c771ff1
noncomputable def c1934tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f996f71dc67e65b8c7719f990371dc67e651dc7719f990231dc6000e0025af9f990000dc67e640047719f994631dc6
noncomputable def c1934tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055128238) c1934tlrl c1934tlrr
noncomputable def c1934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087081457) c1934tll c1934tlr
noncomputable def c1934trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77837fae67e65bdef718000023fade000118feb79f99037bdc67e6408ef719f99463bdc67e65b8ef719f99477bdc6
noncomputable def c1934trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xebe001b8fe05f80dc63f817e47718fe05f9bdc63f817e46318fe01dfbdfeb9817e00118fe05f808c63f817e6e318fe
noncomputable def c1934trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32153008870) c1934trll c1934trlr
noncomputable def c1934trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbee3fe57002e00278dc00b823fe57002f18ff95cebe477b8fe3af918ee3f8ebe6e3b8fe3af80dee3f8ebe6f7b8fe
noncomputable def c1934trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xefcef7197f3bf3b8c65fcefc837197f3bf31dc65fcefc823197f01d71dff95c075ef7fe573bf200465fcefcc63197f
noncomputable def c1934trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31544835671) c1934trrl c1934trrr
noncomputable def c1934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013077752062) c1934trl c1934trr
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171374517702) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xdeff1dfc1bfee3f8c7e08ff7bdc77b06f7b8ee31d823b00371fd77b8c77106e3b8c63188231002200240010000), (unpackWindows 6 3 5 0xefc801701de03ac0038000), c1934t⟩
theorem c1934tlll_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlll.values = true := by
  decide +kernel
theorem c1934tllr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tllr.values = true := by
  decide +kernel
theorem c1934tll_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029852741577) c1934tlll c1934tllr (by decide +kernel) c1934tlll_closed c1934tllr_closed
theorem c1934tlrl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlrl.values = true := by
  decide +kernel
theorem c1934tlrr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlrr.values = true := by
  decide +kernel
theorem c1934tlr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055128238) c1934tlrl c1934tlrr (by decide +kernel) c1934tlrl_closed c1934tlrr_closed
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087081457) c1934tll c1934tlr (by decide +kernel) c1934tll_closed c1934tlr_closed
theorem c1934trll_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trll.values = true := by
  decide +kernel
theorem c1934trlr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trlr.values = true := by
  decide +kernel
theorem c1934trl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32153008870) c1934trll c1934trlr (by decide +kernel) c1934trll_closed c1934trlr_closed
theorem c1934trrl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trrl.values = true := by
  decide +kernel
theorem c1934trrr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trrr.values = true := by
  decide +kernel
theorem c1934trr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31544835671) c1934trrl c1934trrr (by decide +kernel) c1934trrl_closed c1934trrr_closed
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013077752062) c1934trl c1934trr (by decide +kernel) c1934trl_closed c1934trr_closed
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171374517702) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 7736279447
noncomputable def c1935tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff000310fcf0ff3c0cff0333c3ccf0f03c00000303c00cf00f3c
noncomputable def c1935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc4f0fd03fc43ff13ffc433f13cfc4f0f1fc0c430f1fc3c7f3f1
noncomputable def c1935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1935tll c1935tlr
noncomputable def c1935trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff8f3fe0c3f8f0fe00ff8fffd003c80ffd0cff4f3fd0fff40ff2
noncomputable def c1935trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcf3cf3ff3cf0ff3cf0cffc33ff00f0fff8fffe0c33c33cf
noncomputable def c1935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1935trl c1935trr
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1935t⟩
theorem c1935tll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tll.values = true := by
  decide +kernel
theorem c1935tlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlr.values = true := by
  decide +kernel
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1935tll c1935tlr (by decide +kernel) c1935tll_closed c1935tlr_closed
theorem c1935trl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trl.values = true := by
  decide +kernel
theorem c1935trr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trr.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1935trl c1935trr (by decide +kernel) c1935trl_closed c1935trr_closed
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 14136279447
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfefff40f2f3fbc310ff7c3c0000c3c00c4ffd
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 21816279447
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f233fbc310000c3c00c43fd
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 23096279447
noncomputable def c1938tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4f03103fc43ffc00000303c0cff00031
noncomputable def c1938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f800f203fc83ffd0cff4f3fd03ff4fffd
noncomputable def c1938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1938tll c1938tlr
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffc30ff3fffbf03f03ff803fe0cff8f3fe0fff8f0ff
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1938t⟩
theorem c1938tll_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tll.values = true := by
  decide +kernel
theorem c1938tlr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tlr.values = true := by
  decide +kernel
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1938tll c1938tlr (by decide +kernel) c1938tll_closed c1938tlr_closed
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 184319447
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff40f233fbc310000c3c00c40fd
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 440319447
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c303cbff10ff4cfefcc4031f0c4c3c00003003cf3cf1
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 504319447
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c303cbff10ff4cfefcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 568319447
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000cc03f00f3c
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffe030c0f20cf43fd0cc8cfe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 632319447
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c30333f83fd03c8ffef3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 888319447
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c8cfe3ffbc310000c3c00c43fd
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 1080319447
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe0ff7cf1ffc40f20cc4031f0c4c3c00003c03cf3f31
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 1272319447
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233fbc310000c3c00c43fd
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 2619399447
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33700313c0c4f0cd0cff3f3fc00000303ccc0f00031
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fcc3f803fef0ffbfff2f03c80ff23ffc830fe
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 9019399447
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fef003c00f203fc830fe000c4f03100000303c0cff0f0cd
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 21819399447
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3cf34f0f13cfc4fff10fff0003100000303c0cff0f031
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fff3ffc3ffef00ffc0ff00ff833fe003c80ff20c3f80ffe
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 23099399447
noncomputable def c1950tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a040768000489ac760000a04f58ae6bde48ee2b9af79371d80002813d6202af790003812bacc000eb9aeb30f588000dbc0000000040000380026948ee200036f23b880abde4
noncomputable def c1950tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb9ae67800380095b6000135cce080000045382000095cce08000012b99eac7735cecb771d9573b2d01eb35cecb407a9573b2ddc760016cb407a8009b2dac7655cecb771dcd73b2d
noncomputable def c1950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962856368941) c1950tll c1950tlr
noncomputable def c1950trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdc7655e636807acd798da01ea55e636ab1d800f8dadc76003e36ab1d95798da000f35cd75b71dae6b9c6000e55cd75807aae6b9c6ac7602ae71b71d80ab9c6ac76b9ae71807a800f8da
noncomputable def c1950trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf5b2e6bccf8eecb9af33cf5b00abccf8eec0001e5cf5b00007a78eec02af33e3b895735ee3d6335cd7ba3b880055eedc7735e6368f5880055ee3d6255cd7ba3b8cd735ee
noncomputable def c1950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962937583834) c1950trl c1950trr
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32884046278) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d732ae6b9ac09580ab001200140010000), (unpackWindows 7 3 5 0x1b8eeb1d80f58ee27ac40038000), c1950t⟩
theorem c1950tll_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tll.values = true := by
  decide +kernel
theorem c1950tlr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tlr.values = true := by
  decide +kernel
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962856368941) c1950tll c1950tlr (by decide +kernel) c1950tll_closed c1950tlr_closed
theorem c1950trl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trl.values = true := by
  decide +kernel
theorem c1950trr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trr.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962937583834) c1950trl c1950trr (by decide +kernel) c1950trl_closed c1950trr_closed
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32884046278) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 3899439447
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2f03cbf0cd3c0c4f0cd003c8f3fcfcff3303c00000303c0cff00031
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f30ffbc3feccc3c30fecc3f8fff20ffcb3ff2fffc803fe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 7739439447
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc7cf130c7c313cc4cfc3ff0c3c000003c3cf0031
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f33f83fe3ff80f20fcbccdf037f0dff340fe
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 10299439447
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f037c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3fe3ff8c0f0fc803ef337fcd03c8cfe
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 16699439447
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32f337fcd3034031f0c7c0d3ff0cfcf3f0c3c0003c00f0f3ffc
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffffe00ffc3f0ff8cfef3f83f203cbcf2ffc8ffe
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 20539439447
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1ffc433100c7c31fcc40fc33f0c3c00000c03cf0ffc
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcffe33f83fe00fffcd03cbf0df034f0df3343f2
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 7739479447
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fdfffc4f0fdfc3c4f031fc0c7f3f10fff0ff3c0cff0f03c00000303c3ccf00031
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf3fffcffc03c3ffe3fffbf0cf3cff803fe0cff830fe003c80ff23c3f80ffe
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 10299479447
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffbf00f03fc8f03e0c3f8f0313c3f433fc00000303c000c400f2
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 15419479447
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ea5dc6eb4000000228101da000122407a8009bad000fb8aeb32b778000281000000004000038002694000e04aeb333778000281
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ae6780000045382000095cce080004573382cdf25dc6fb6b7cc771bedadf20016fb737c8005bedadf25dc6fb737cc771bed
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32958258093) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadf3b8ee37ab7c80bb8decdf202ee37807aee3b8de000e5dc5758003c7715d6000e00256d8f5b8005dbebe6e00176f807a80bb8de
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6fb8ef31cf5b80bbcc7be6e02ef31cf5bee3bcc7be6f1dc779af9b80007973d6e5dc779af9b9771de63d6f1dc7798f5b80007a7
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538229115102) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115521950) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x371d80bb8ee25dc7715812b001200140010000), (unpackWindows 7 3 5 0x19be6b7cdf373d6e03d40038000), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32958258093) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538229115102) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115521950) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 21819479447
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fefc0fc00f203fc830fe000c4f03100000303c0cff0f0fd
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 23099479447
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf203fc8f0fd3cff4fffd0fff0003100000303c0cff0f031
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffcfffefc0fff0ff3cff80ffe3c3f803fe0cff83ffe
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 7739519447
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c7c3133c4cfc0000c3c0cf0ffc
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3fe333c3f2f3f7ffd03c8cfe
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 10299519447
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f7c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3fe3ff8ccf0fc833ef3f7ffd03c8cfe
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 20539519447
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1ffc433100c7c31fcc4cfc0ff0c3c00003c03cf0ffc
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcffe33f83fe33ffffd03cbcfdfcf4cfd3ff43f2
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 1342583447
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c7031f0c40fc0000c3cf0f30fc
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfec3c8cf2f3cbcfe
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 1342591447
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034c0dc0c7c3100340fcc3f0c3c0000c00f0f0031
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf33cbcf2c0c80f2c3c8cfe
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 1342623447
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0d03c8cfe00c7c310000c3c03f000d
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 1342639447
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f233f800f00c7c310000c3c03f0c0d
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 1342655447
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3d03c8cfe03f00310003c0030f3c31
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 1342663447
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f40f233f80310000c3c03f3c31
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 1342671447
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4031c0c7c31f0f00fc0003c0030f30fc
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3c8cfe03cb0f233cbcfe
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 1342695447
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f40f233f80310000c3c03f3c31
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 1342703447
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4031f0c43f133f03fc0000c3c03f0ffc
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f20fc8cfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 2622583447
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03340f233fbc310000c3c00c400d
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 2622599447
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c8cfe003fc310000c3c00c40cd
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 2622615447
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0f37ff103340f2fcc4031f0c4c3c00003003cf3cf1
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 2622623447
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0f37ff103340f2fcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
