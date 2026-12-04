import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1823M : Machine 4 := unpackMachine4 3586301547
noncomputable def c1823tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcbf2ca466f32fcc6719bc2bf2ca466f32fc9e719bccbf346466f0afc9e719bc2bf319c66f0002d1919bc2bf336466f32fccd919bccbf2001e6f00000000100000a001e690afc80079bc000b36466f0afcd1919bc
noncomputable def c1823tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f97d196ca97e5f365b2a4057d196ca97e5e005b2a72f50000b1d015e005b2a4057cd96ca900014651854000323361500013651854000328c281000079b0a04000466c281000003cd854af50000b1d
noncomputable def c1823tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1823tlll c1823tllr
noncomputable def c1823tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcbd479b2d172fcb28ca3d2bd479b2d14002b28ca3d2bf319b28f72fcc66ca3d2bf2ca328f72fc9e6ca3d000a79b28f4afc9e6ca3d015eca5b2a5f979e76ca9015f19db2a5f97c676ca97e5eca5b2a4002c66ca3d
noncomputable def c1823tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32f55194b45cbd53652d14af55194b45cbd548ced172f54e33b452bd548ced14af54d94b45cbd4c8ced172f500f3b452bd4c8ced172f5328cb45cbd519b2d14af5328cb452bd403ced14af54e33b45
noncomputable def c1823tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753035299653) c1823tlrl c1823tlrr
noncomputable def c1823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23520046249) c1823tll c1823tlr
noncomputable def c1823trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb48cdec8002b2337b2000b38cdec8002800048a015f4651995f97d194665000a03cdec8057cd94665015f48cd995f97d233665015f38cd995f9780f3665015ec8cd995f97b2336657e5f38cd995f97cd94665
noncomputable def c1823trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32fcce337dacbf2c8cdf68afcce337dacbf203cdf6b2fcb28c7da2bf203cdf68afcb2337dacbf319b1f6b2fc9e6c7da2bf319b1f6b2fc80007da000b4651ec8afc80007da2bf279b1f68afcb28c7da
noncomputable def c1823trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752437170) c1823trll c1823trlr
noncomputable def c1823trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f97800754f7e5f46522cc057800754f7e5f48ce2cdf97b2338b37e5f38ce2cdf97cd948b37e5e0000e0f2fcd1947da01520000e0f2fccd947dacbf348cdf68afccd947da2bf34651f69f9780f38b3
noncomputable def c1823trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f97b28c8d37e5f19b234c057b28c8d37e5e79b234df97b29154f015e79b234c057c66c8d37e5f19c553df979e7154f015f19c553df97d19154f7e5f364553c057d19154f015e79c553c057b29154f
noncomputable def c1823trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23569438031) c1823trrl c1823trrr
noncomputable def c1823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 755060914138) c1823trl c1823trr
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23489099365) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa3293652919ce33646603cd948c6713ce346466c8b28c8cd879b00038000), (unpackWindows 6 3 5 0x32fc95f97e5e02bc0028000), c1823t⟩
theorem c1823tlll_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tlll.values = true := by
  decide +kernel
theorem c1823tllr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tllr.values = true := by
  decide +kernel
theorem c1823tll_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1823tlll c1823tllr (by decide +kernel) c1823tlll_closed c1823tllr_closed
theorem c1823tlrl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tlrl.values = true := by
  decide +kernel
theorem c1823tlrr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tlrr.values = true := by
  decide +kernel
theorem c1823tlr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753035299653) c1823tlrl c1823tlrr (by decide +kernel) c1823tlrl_closed c1823tlrr_closed
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23520046249) c1823tll c1823tlr (by decide +kernel) c1823tll_closed c1823tlr_closed
theorem c1823trll_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trll.values = true := by
  decide +kernel
theorem c1823trlr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trlr.values = true := by
  decide +kernel
theorem c1823trl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752437170) c1823trll c1823trlr (by decide +kernel) c1823trll_closed c1823trlr_closed
theorem c1823trrl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trrl.values = true := by
  decide +kernel
theorem c1823trrr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trrr.values = true := by
  decide +kernel
theorem c1823trr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23569438031) c1823trrl c1823trrr (by decide +kernel) c1823trrl_closed c1823trrr_closed
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 755060914138) c1823trl c1823trr (by decide +kernel) c1823trl_closed c1823trr_closed
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23489099365) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 6146301547
noncomputable def c1824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c4031c0c4ffc33f3cfcfff0fc00f033c0330000003030c0f303fc0
noncomputable def c1824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd3c3430dcc37f0d303400dc034f310cc7331fcc7c0d
noncomputable def c1824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1824tll c1824tlr
noncomputable def c1824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cc333c0cfc33cccfff2f3c8ff2fcc8c32f0c8f3233c8033
noncomputable def c1824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3f3cfc33ff0f033fccf0c3f00ff03fff30fcf3f3003f30f
noncomputable def c1824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1824trl c1824trr
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1824t⟩
theorem c1824tll_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tll.values = true := by
  decide +kernel
theorem c1824tlr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tlr.values = true := by
  decide +kernel
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1824tll c1824tlr (by decide +kernel) c1824tll_closed c1824tlr_closed
theorem c1824trl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824trl.values = true := by
  decide +kernel
theorem c1824trr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824trr.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1824trl c1824trr (by decide +kernel) c1824trl_closed c1824trr_closed
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 8706301547
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c833103343cd33f0ffc0000c3c3cf0031
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333c8ff2f0cfff3
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 9986301547
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c0d3c343cd00c43310000cfc3ff000d
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333c8ff2f0cfff3
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 12546301547
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc83cd30c8f323ff003100000c033f0331
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 15106301547
noncomputable def c1828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cc00003c00fc03fc0
noncomputable def c1828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfff00310cc4c0d
noncomputable def c1828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1828tll c1828tlr
noncomputable def c1828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc8fcd3337ccd0f37fcd
noncomputable def c1828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c1828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1828trl c1828trr
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tll_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tll.values = true := by
  decide +kernel
theorem c1828tlr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tlr.values = true := by
  decide +kernel
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1828tll c1828tlr (by decide +kernel) c1828tll_closed c1828tlr_closed
theorem c1828trl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trl.values = true := by
  decide +kernel
theorem c1828trr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trr.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1828trl c1828trr (by decide +kernel) c1828trl_closed c1828trr_closed
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 16386301547
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c3fc3032fc03403cd0cfc8000d0c03400310000030fc03cc4f00d
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 18946301547
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc343cd0c34c0df034f0d0cc7ffc00c7cfc0000cfc3ff000d
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcfcff2f0ccf32ff34c3233cbf33
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 21506301547
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3333c8ff2f0fc3310f34ffc0000cfc00c4c32
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 22786301547
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccd0f34fcd00c43310000cfc3ff030d
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf333c8ff2f0cfff3
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 25346301547
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83cd30c803100003c033f0331
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 1032709547
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dc3343cd3ff00310000cfc0ff03f1
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccfce0cc8f32333bc33
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 1035909547
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19660133ad9ab2c0000e080560133ad9000138cca040000133715655804ceb64000267199c000a00266b2acb000999c00000000400acb000999cb32c00266700000002281
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558000483000e04ce2ec002a67164eb32a0025938acb000964e658e000120c0560133b462b2a00259399560000b26000099b8e08002800058a65980002c9aaca800964e
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3078149374850) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 11 3 5 0x1665aacb1596b32b5654acab2cc655802b00028000), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3078149374850) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 1045509547
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd30c803103c43f133f03fc000003c0cf0ffc
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf33338fce3cc8c0e3c3bc33
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 1048709547
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c83f10c343cd0ff0ffc00000fc33f0031
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf330cfc333cc8cce3f38f33
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 1064709547
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdf3343cdffc43f13fc7c0d33c4031f0c7cfc0000cfc0ff3cf1
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f0cccf33ff8cfef3fbffe3cfbc3e0cf833230cbc3230fbf3e
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 1077509547
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccffe0cc8cfef0cc3f10f343fc0000cfc00c4c32
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 6146317547
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30320c3c83f0d00cc4330d00f34ffc00c3f00cc000000f0c03cf000031
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0ff3fccf00f0303fc0f3f33cc0333f00ccf03303ccfc3f3
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 8706317547
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd30c80310cc40cd3cf0cfc00000c030f0ffc
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f0ccff3333c8ff2f0cfcf3
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 9986317547
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8c0d3c343cd3ff003100000c033f0331
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c00ff03ff0ffccfcf33fcbc330ccfff3
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 12546317547
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc803330c8f3233c80310cc4cfc00000c03ff03cd
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00f0ccff33f3ccc0f
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 15106317547
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0f0f0cc0f300fc03c03f000000c00f0000c0
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c3400d3037c0dfff003133f3cfc3ff0331
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1844tll c1844tlr
noncomputable def c1844trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ccf3233c8ff23f37fcd3337ccd0f34c32
noncomputable def c1844trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3f00fcc3ffccfcf3ffcfc3f
noncomputable def c1844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1844trl c1844trr
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844trl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trl.values = true := by
  decide +kernel
theorem c1844trr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trr.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1844trl c1844trr (by decide +kernel) c1844trl_closed c1844trr_closed
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 21506317547
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83cd30c8f323ff003100000c033f0331
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0cc333fccfff3
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 25346317547
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20f34c323cc8ffc00c43c000000c033f0331
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf30ccff330fcff3f
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 1026333547
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc3300c400033f03fd
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 1026341547
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbc33fff43fd3ff4c3233f7c31f0f7cfc0000cfc00c7cfd
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 1029549547
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c31f0c4cfc0003000c0f3cfc
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f038ccef338c320ff4ffdfff7c32
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 1032749547
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3fd30c8ccec0c703d0000cfc00c43fd
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 1035949547
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70310fc73f133f3cfc00000fcc3f0031
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccef338c3300c8c32cff4ffdfff700e
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 1061549547
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0f8cfef3f8c320ff4ffdfff7c32
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 1064749547
noncomputable def c1853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc32fff4c3233fbc3d0ff7cfc0000cfc00c4ffd
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  decide +kernel
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 1067949547
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3e30cbc3233f83fd3ff7cfc0000cfc00c7ffd
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 6146357547
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30031fcff00031ccff330fc0cff0f3fcfc303c0c03c30300c00000000c03030030fc
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fdc0ff4c3fdfccf7333d3ccf403fdfccc733313ccc7c331c0cc4c3310ccc4333d
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c033000cf00333c3c830f2cc3cbf0f2ffff73ffd3fff7cffdc3ff4cffd0fff43032
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3c30cfcc33f33cf3033cf00ffc03f000f3c3cff0f33003fc0cf
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 12546357547
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f0cccf230c8f323fc80310cc4cfc00000c03ff03fd
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00ff3cfff3303cf0f
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 15106357547
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc320ff4ffdfff7c33
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 16386357547
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff4c32f0cfc3d0ff7cfc0000cfc00c4ffd
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 18946357547
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cbc33f0fc3fd3ff7cfc0000cfc00c7ffd
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 22786357547
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30cbc3300c400033f03fd
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 25346357547
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83fd30c803100003c033f0331
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 8706373547
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30c80310cc40fd3cf0cfc00003c030f0ffc
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333c8ff2f0cfff3
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 12546373547
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20ff4c323cc8ffc00c43c000000c033f0331
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 15106373547
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3103cc7f3fc0fff3fffc0c3f3f0fc000000fc0fc0f033fc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ff23c0ccf0ff3fff4303200ff4f3fd03ff433f2
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 21506373547
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccf23fcbc3f0ff40310cc4cfc00003c03ff0c32
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 25346373547
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83fd30c803100003c033f0331
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 1029581547
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc7c3100c4c3133c4cfcf3f303c0003000c3f33fc
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38c32f0c8ffdffc43fdfff7c0e
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 1032781547
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc703d0fc73f13fc703133c7cfc0000cfc00c7cf1
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0ccccef338fcefff4c320ff73fd3ff7c0e
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 1035981547
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdffc73f13fc43fdc0c7cfc00c70fc00000fc33f03f1
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc333f383cecf3bfce33380cec33800e00c8c32c03bcce
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 1064781547
noncomputable def c1870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330c8ffdfff4cfef3f7c3d33f40310000cfc0fc43fd
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1870t⟩
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  decide +kernel
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 1067981547
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefff8cfef0cbc3ef3fbffd0ff4ffd00c400033f3cfc0fc4c32
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 3586389547
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330323c3cbc3fdf03f403fd0c0cbc031f00f730fc0000030fc000c4c0fd
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cffcf3cf0cf3c0cff00ffc33c0ff23ffc8f3f20cfcb33f2fcfcbfff2
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 9986389547
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320cf43fd30c80310000cfc3ff003d
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333fcf30fcbc33fccfff3
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 12546389547
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff200cccf230c8f320fc80310cc4cfc00000c03ff03fd
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03fff3fccfcf3003c30f
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 22786389547
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcbc3333fc3fd0000cfc00c4c32
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 25346389547
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20ff4c3233c803100003c033f0331
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 3586397547
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff40ffdf00f7c0fd00ff43ffc000c430fc000000fc00cff00f31
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c0ff33ffccf0cf3c0ccf0f30c0c833f20ffc8f3f3
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 6146397547
noncomputable def c1878tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf388a0400000f5795ea70001f5831260007d602a70001f58000000022814f52001f583a9800ebd48c4a003af5200028007aa40000000040000055e71002a6003af5225d48007d60
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d5e748a2a7a001d3aa5d480faee1015203ebb853d480faee1000a00012293d49d7aec1975275ebb0538900faeb1ea7a03eae9712e80faba5015275ebb053891d7aec1
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729742814117) c1878tll c1878tlr
noncomputable def c1878trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31260000c1fea70000307d3d48000c1f4e300000e0c0001eaf3839752000307c0548000383ea700000e0fa9e80eb4eac4ba001d3a8a9e80eb4eac4ba03ad3aa4cc0000383
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25d49f578774e247d5e1dc0549f578774c24001d7ae50900075eb4f527d5e1dca9800fa95fea6003ea57ca9c00f593f4f52001f0be5d48007c2f4e24001d95f12800fa95f
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22714973215) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4028276700394) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3e807a9eaf01d7579c0038000), (unpackWindows 15 3 5 0x18977a9e953dea7054e13896250ea6054c31264ba94f5202a40028000), c1878t⟩
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  decide +kernel
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729742814117) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  decide +kernel
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22714973215) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4028276700394) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 8706397547
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30c80310cc40fd3cf0cfc00003c030f0ffc
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ffccfcf333c8ff2f0cc3f3
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 9986397547
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8c3d3cf43fd3ff003100003c033f0331
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0ffc3c0cff3cc3f33fcbc33fccfff3
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 12546397547
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20ff4c323cc8ffc00c43c000000c033f0331
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003fcf3f0cff330fccc0f
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 15106397547
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdf0f40fd0cc7ffc00c4c3df3f3c3c33f03c00003c0030f0ffc
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cccf23fcbffd0ff4ffd30c83f3
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 16386397547
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f4031f0c4cfc00003c0f3f0331
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fcccf230cbc323fcbc3f
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 18946397547
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83fd3ff7ffdf3f003100003c033f0331
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3fcbc330fcccff
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 21506397547
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcfff0cccf23fc83f30ff40310cc4cfc00003c03ff0c32
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 25346397547
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83fd30c803100003c033f0331
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 12549445567
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc83ce33c8c323cc83f200c43fc3ff00fc00000c033f0331
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccff03c00f303fcf3f0cff33ffcc30f
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 25349445567
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc833130c8cf233f03fc00003c003f0031
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0f3bc330fcccff
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 1032661567
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc320f3800d0000cfc00c40cd
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1032669567
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc00e0f380cd0000cfc00c4c32
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 1032693567
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320f3bf330f340310334cfc00003003ff0c32
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 1032733567
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cef0cc0fd30c80ce33f00310000c0030f003d
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 1032741567
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff383ce30cbc32cf380fdf0c4c3d00c400033f3cfcc0c70fd
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 1032749567
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e0f3b3cec0c40fd0000cfc00c4c32
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 1032781567
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f100c70310000cfcf3f0cf1
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0cc3cecf38fcef038cce03f70fd30cbcce
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 12555845567
noncomputable def c1896tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323ff00310cc4cfc00000c003f03fc
noncomputable def c1896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce3fc800e0c38cf20cc8f3203c83f2
noncomputable def c1896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1896tll c1896tlr
noncomputable def c1896trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3300ccc33f0cff33
noncomputable def c1896trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c1896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1896trl c1896trr
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896tll_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tll.values = true := by
  decide +kernel
theorem c1896tlr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tlr.values = true := by
  decide +kernel
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1896tll c1896tlr (by decide +kernel) c1896tll_closed c1896tlr_closed
theorem c1896trl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896trl.values = true := by
  decide +kernel
theorem c1896trr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896trr.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1896trl c1896trr (by decide +kernel) c1896trl_closed c1896trr_closed
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 15115845567
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc803230cb3f200c4cfcf3f00fc0003c3cc3f3031
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc333f3bfcef0cfcce0f3b0cec0380ce333b3ce
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 25355845567
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc803230c8cf233f003100003c003f0331
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f303383ce30cfc3f
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 4879045567
noncomputable def c1899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f00fc00000c0c3030fc
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8c3233cbf310cc73313cc7032
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1899tll c1899tlr
noncomputable def c1899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf3800ecfc8ff2ffcb00e
noncomputable def c1899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc0f00ccc33f0cc0cf
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1899t⟩
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tll.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tlr.values = true := by
  decide +kernel
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899trl.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899trr.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 8719045567
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff33cc803130c8cfc00003003ff03ce
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 12559045567
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f0ccff23cc8cf20f380310cc4cfc00000c03ff0c32
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffcffc3c0cff33cc0ff03fff3fccfcf3003cf0f
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 21519045567
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f0f3bc3303fccf20cc4c323ff00000f00cfc00c4ff2
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 25359045567
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce30c8cf23fc803100003c033f0331
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcfc3f03ffcff
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 1045445567
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30f3bc33fccc03130c8cfc00003003ff0f32
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 8728645567
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c8f3233f0ffc0000c3c3cf0031
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf303383cef0cfff3
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 12568645567
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20f38c323cc8cf23ff003100000c033f0331
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 21528645567
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc333fc83cef0fc33130c8ffc0000cfc00c4cf2
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 25368645567
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c033f0331
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 12571845567
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc83ce33c83323cc83f20cc4ffc00c4cfc00000c00ff0c32
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3c30f3c3cccf303fff3003fcf3fccccf33fcfc0f
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 15131845567
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3200cbffc00c4c320ff0cfcf3f3f3c0003c3c03f0ffc
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fcccf3f3cfff33cccc33f0cc3ce0c38cce3f3bf33
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 25371845567
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc8c320cc8cf20ff003100003c033f0331
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ff0cccf30fcccff
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 2335045567
noncomputable def c1912tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f33c0c0f333c03030c00003000cc003c0
noncomputable def c1912tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31fff0031f3f33fc3ff0c31
noncomputable def c1912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1912tll c1912tlr
noncomputable def c1912trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3bff20f38fce33cbcf2f0c8f32fcc8ff2
noncomputable def c1912trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccfffcfc0f0ccff33f3cc30f
noncomputable def c1912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1912trl c1912trr
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912tll_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tll.values = true := by
  decide +kernel
theorem c1912tlr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tlr.values = true := by
  decide +kernel
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1912tll c1912tlr (by decide +kernel) c1912tll_closed c1912tlr_closed
theorem c1912trl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912trl.values = true := by
  decide +kernel
theorem c1912trr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912trr.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1912trl c1912trr (by decide +kernel) c1912trl_closed c1912trr_closed
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 3615045567
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa00016297d5bbfaee1842a0000e0b1080000ad92af004ceae7abc0133ab90156efebb840003922281eaf1377f5000000002281000a00266b000000001000001372440210a800999c2af1377f5017880009ab1
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17d5a66ec7feaf004b215d78800168575e2099bbf0c000266e483015699bb09cabc012c857854e000120cabecddf5eaeafb377d7a978a800964e000004cdc5b10a8000b26c42004cdd580558000483
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752653706) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26ef81334cdd37240048000), (unpackWindows 11 3 5 0x1d5f4abef5782af1085578862105f5602ac0028000), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752653706) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 4895045567
noncomputable def c1914tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800058a000b3725628000392228101578c7e7d0000000228100018fcce08abd031f9dc00218c7e770000631f99c000000004000004dc9100000a00266b0000631f9f4
noncomputable def c1914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21760318c7e07580c631f97d60018c7e85d800631f81d60018c7e01d80c631f800863f3bd201578fcfba8abd0133bbad5d80003098002e3f3a2e00018fcfb080760018c7e
noncomputable def c1914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1259286) c1914tll c1914tlr
noncomputable def c1914trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe8318fb32afa0c63ecc0038318fb3015699bb49d7ab8018fb3042e0c63ecc0558000483000099b920c1d66318c7e01d98c631fa1766318c7e5f598c631f80007e74817
noncomputable def c1914trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b8c7d93cabee31f64f2afa0c7d93c003e31f64f042f8c7d93c003831f64f042e0c7d93cabee318fb3042f8c63ecc00ee318fb35eae002593c00e831f64f
noncomputable def c1914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1043435443) c1914trl c1914trr
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1637996399742) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c7c18fe318063000631f981334cdd37240048000), (unpackWindows 10 3 5 0xabe801d2af4bd5c10b80100156001c0028000), c1914t⟩
theorem c1914tll_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tll.values = true := by
  decide +kernel
theorem c1914tlr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tlr.values = true := by
  decide +kernel
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1259286) c1914tll c1914tlr (by decide +kernel) c1914tll_closed c1914tlr_closed
theorem c1914trl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914trl.values = true := by
  decide +kernel
theorem c1914trr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914trr.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1043435443) c1914trl c1914trr (by decide +kernel) c1914trl_closed c1914trr_closed
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1637996399742) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 8735045567
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323cf0cfc00000c030f0ffc
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f0ccff3303383cef0cfcf3
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 11295045567
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c38c0e0c383f23cc8cf23fc803200c433133f000003000fc3ff0c32
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3c00ff03cccff3ccf33fccfc3300ccc330ccfff3
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 12575045567
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf380333cc8cf23fc80310cc4cfc00000c03ff0c32
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00f0ccff33f3ccc0f
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 16415045567
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ee20026ac400039222815e620026ac400280099ac000000004000004dc91008c6a00266700000002281
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cdc58002800058a000b372562b7188000ad9cc7604ceae771d8133ab9cc620002b6631a8000382
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737796111033) c1918tll c1918tlr
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ee2005a35f71d812c8d75e62005a35cabc812c8d75e6299bb71e3b8a66edc7cc7604b235c000266e4838d4e000120c0558000483cc6204cdd5b71a8000b265e6a002593a3ba800964edc6204cdd58055a66eca7
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3511806855974) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1334cdd37240048000), (unpackWindows 11 3 5 0x1b8ef31d95798c6b1dc5798ee31cc6202ac0028000), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737796111033) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3511806855974) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 17695045567
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7cfc00000c033f0ffc
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf038ff2ffc8cf2f0c8f32fccbcf2
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1919tll c1919tlr
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf30ccff33ff3bcce0f38fcef0cfff3
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 18975045567
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f38ff20f38cf230c8f320fc80313ff3ffcf3f00000300cfc0ff0331
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccffffcfcf33fcff33f0cc33333cfc3f
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 21535045567
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23ff003100000c033f0331
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0cc333fccfff3
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 24095045567
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338cf23cc80f23fc80310cc4cfc00000c03ff0c32
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffcf3ffcc3333f3bc33fcccc3f
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 25375045567
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83ce30c8f3233c8ffc00c43c000000c033f0331
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf30ccff330fcff3f
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 1061445567
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xffbc3300c400033f0c32
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 1064661567
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc320ffb3fec0c700d0000cfc00c4ccd
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 1064669567
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefff83fef0cb03ecffbccd30c4ccd00c400033f3cfcc0c4c32
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 1064701567
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320ffbf333f3430d3334ffc0000cfc00c4c32
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 1064709567
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf133340310000cfcf3f3c31
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8f3ef0cbc3e0cfbf3e
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 1064733567
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4cfc0003c00f0f3cfc
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef3f4c3233f83fe
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 1064741567
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8c32f0c8ffe33f7c31f0f7cfc0000cfc00c7cfd
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
