import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1822M : Machine 4 := unpackMachine4 3279757217
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf340cd0fc400dc3340f1ffc0031f3c003030c0cf03fc30f1
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33f00f3ccc00f0c3c33300cf0333338c0e033b0ce3f3b333
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 3279917217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cd00370f10fc40cd00c4ff0ffc0cf000c0c30f3c00f1
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf033f0cf0c3cf33c03f30f0ccc033c0cccce30c8c0e3f3b333
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 4557197217
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cdc3c400d0334ff0ffc0cf000c0c30f3c00f1
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3c333ccccf3330380333f340c20f0b033
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 4557357217
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23f340020f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c3cf33003f30f0ccc033c0cc0ce0038c0e0f3b333
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 4557517217
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23f340020f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c3cf33003f30f0ccc033c0cc0ce0038c0e0f3b333
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 4558157217
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3333433cd003c73ff03ffc0c0cdccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc0f0f0ccccc033330cccf330c03803c203f080c020ff34000203c083c0e
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 4558797217
noncomputable def c1828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0c31f0c7cf000c0c3033c0ff0
noncomputable def c1828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f34ccd30340cdc3343cd
noncomputable def c1828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1828tll c1828tlr
noncomputable def c1828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc0ec0cc3f2f0c80f2c3cb3f2
noncomputable def c1828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f00f3ccff33003c30f
noncomputable def c1828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1828trl c1828trr
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1828t⟩
theorem c1828tll_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tll.values = true := by
  decide +kernel
theorem c1828tlr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tlr.values = true := by
  decide +kernel
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1828tll c1828tlr (by decide +kernel) c1828tll_closed c1828tlr_closed
theorem c1828trl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trl.values = true := by
  decide +kernel
theorem c1828trr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trr.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1828trl c1828trr (by decide +kernel) c1828trl_closed c1828trr_closed
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 4558957217
noncomputable def c1829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f200c8c32cf34fcdff37c32
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1829tll c1829tlr
noncomputable def c1829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0330ccf3330f38fce30380ce3338033
noncomputable def c1829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcc3cf0f003f00f0c3ff0f
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1829t⟩
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tll.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tlr.values = true := by
  decide +kernel
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829trl.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829trr.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 4559117217
noncomputable def c1830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c1830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec0c80f20fc8fcd33343cdcf34032
noncomputable def c1830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1830tll c1830tlr
noncomputable def c1830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300cf03330cc3ce30380cec33b3ce
noncomputable def c1830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c30f3ccc00f303f30f
noncomputable def c1830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1830trl c1830trr
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1830t⟩
theorem c1830tll_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tll.values = true := by
  decide +kernel
theorem c1830tlr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tlr.values = true := by
  decide +kernel
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1830tll c1830tlr (by decide +kernel) c1830tll_closed c1830tlr_closed
theorem c1830trl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trl.values = true := by
  decide +kernel
theorem c1830trr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trr.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1830trl c1830trr (by decide +kernel) c1830trl_closed c1830trr_closed
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 4559437217
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cfc0ff0ffc0cf0f3c00f000c0c30c3c03f0
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23f37fcd00cb0cd0f37ff1cfc4ff103373cd
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc3333f3bfce00ccccef338c0ecfc800e03383ce
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cffc3c0cfc33c30fcc3c00f3ccff33c03cf0f
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 4559597217
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc803203cb3cd03370cd0f34fcd
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330ccc3ce30380ce3338fce
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 4559757217
noncomputable def c1833tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ff003c7cf000c0c3033c0ff0
noncomputable def c1833tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3c8fcdc3343cdcf34032
noncomputable def c1833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1833tll c1833tlr
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f30f033c00fccccf330c3f033cf380330338ff20038c0e0f38333
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1833t⟩
theorem c1833tll_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tll.values = true := by
  decide +kernel
theorem c1833tlr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tlr.values = true := by
  decide +kernel
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1833tll c1833tlr (by decide +kernel) c1833tll_closed c1833tlr_closed
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 5836877277
noncomputable def c1834tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33033cccffc0f3f00ffc0fff00cfc330f03c3c33030000c030300c3c333f0
noncomputable def c1834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcd0ff340fcd30f3433cdc3f34c0cd00f3400cd003c700f1c033703cd
noncomputable def c1834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1834tll c1834tlr
noncomputable def c1834trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33c3cccc33300ccf03330cccc0033c00ccc3ce0c038c0ce33f38c033
noncomputable def c1834trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcfc3f3c03cf0033f00cfc0f3f000f03c3c0ff30fccc03f30003f0f0f
noncomputable def c1834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c1834trl c1834trr
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c1834t⟩
theorem c1834tll_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tll.values = true := by
  decide +kernel
theorem c1834tlr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tlr.values = true := by
  decide +kernel
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1834tll c1834tlr (by decide +kernel) c1834tll_closed c1834tlr_closed
theorem c1834trl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trl.values = true := by
  decide +kernel
theorem c1834trr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trr.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c1834trl c1834trr (by decide +kernel) c1834trl_closed c1834trr_closed
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 5836877457
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c0f0f0cccc300e300cc03f33033400f13c034f0f0000c330300c3f033cd
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 5836877477
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34300e0cf34c0cdf033733cd003c430fccc3f0f0f0000c33030fc3c300f1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f3f0f33c3c0f0fc3c3fcf0fc0fccf33300fcc3333300cfc033cccccc3f3
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 8396877217
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc000f1ccfc0f3f0cffc33f303c3c00c30000c33030cf0c0fcf0
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccc300e0f038cfcd3333433cd0ff34c033
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 9677197217
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xba9800caa9000a01c7174000000328100011c38a040550003c25314c0000a07453000028100000000600aa48000180016e000e38275d0000281
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa01e2eac0550000483d4d4000183c0000e38717d4ea00034c80028e38d3a298a0000c0aba28000302000a0001438ba98003546
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24964962785) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c7001c40018000), (unpackWindows 11 3 5 0x13ae805d6a752ea602ab45318a6ae8a53140028000), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24964962785) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 9677357217
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd18c0000c08ba9000caa9000a01c7174c6300003020000000ca04000470e28100000000600aa48000180016e000e3800550003c25
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa01e2eac0550000483d494000183c0000e38717000a38e34e8ba9000354695740000c08002800050ed4aa00034c805d0071962
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2998692479746) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c7001c40018000), (unpackWindows 10 3 5 0x255d00bad4aa5d480555746d18c63180028000), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2998692479746) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 9678157217
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303340c31003c433f0000c330303c3c03ff0
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c333303ccc0c0e03f343f020c038c033
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 9678637217
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f300cc33330fcc833cd0ff34300e003c4fff0030c4f0f0000c330303cfc0c0cd
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 9678797217
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd030c400f13cfc4f031000c330303c3c3f031
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3333f003ff0cefc0c83f320c038c033
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3300), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 9678957217
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd030c400f130334f031000c330303c3c3f031
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3333f003ff0ce0fcc8f3f20c038c033
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3300), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 10957197217
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333303c3c300e0300833c2300cc00f130334f0f0000c3303003cc433cd
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 10957357217
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c33330003c00ce00f08300e300cc0c020cf340002003c40030cc0c0f0f0303340f02
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 10957517217
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0cccc0f330c0380fcd03008c033303343ff0003c4f0f0000c330300cfc033cd
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 10957837217
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0cd3cfc33ff03ffc0f0f03f3c33c30000c33030cfcc333f0
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccc300e0f0383fcd0cf34cfcd03008c033
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 10957997217
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c030f03c3c03cf00f0c33c30000c03030cc0c33f30
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd000c400f1000373ff0ccfc0f3f00ffc0fff0
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0383002030083c0203f34cfcd3333403cd0cf343fcd
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f03ccccf330fccc0333000ccc033330cc3333
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 10958157217
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd33334fff03cfc33ff0003c4f0f03f3c33c30000c33030cfcc333f0
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccc300e0f038000233f343fcd03008c033
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 10958317217
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0cfcc030f03c3c03c30000c03030cc0c33c30
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334fff0003c43ff00cfc333f03cfc33ff0
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1850tll c1850tlr
noncomputable def c1850trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0ff340c020c0380fcd3333403cd0cf34cfcd
noncomputable def c1850trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3ccf330fccc3333300cccc3300ccc0f33
noncomputable def c1850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1850trl c1850trr
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850trl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trl.values = true := by
  decide +kernel
theorem c1850trr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trr.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1850trl c1850trr (by decide +kernel) c1850trl_closed c1850trr_closed
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 10958637217
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf130334fcf00cfc03ff00c3c0f0f0000c330300fcc03cf0
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03330cccc0f33030c8300e00f3433cd03f34c033
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 10958797217
noncomputable def c1852tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f0cffc0f0f0000c33030cc3c333f0
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf34c3cd0cf34c0cd0fcc400f1fc037f0cd
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1852tll c1852tlr
noncomputable def c1852trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf038fff20c038f0f20ff37ffcd030c8f3f2
noncomputable def c1852trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3cf30f03c3c3f3330ccc333333cccf00f
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c1852t⟩
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tll.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlr.values = true := by
  decide +kernel
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trl.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trr.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 10958957217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c833cd3c0c800f1000c330303c3c0c0cd
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3333f003ff0ce0fcc8f3f20c038c033
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3300), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 10959117217
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0cccc3f330c0383fcd030c8c03330334fff0003c4f0f0000c330303cfc033cd
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 10959597217
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0cd3cfc33ff03ffc0f0f03f3c33c30000c33030cfcc333f0
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccc300e0f0383fcd0cf34cfcd030c8c033
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 10959757217
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3333433cd003c73ff03ffc0c0cdccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3303c3c3333300cccc3333ccc0ff20c03800f20ff340c3200fc83c0e
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 16077037217
noncomputable def c1857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c303030c0ff0
noncomputable def c1857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34c0df3c4ff1ffc40cd
noncomputable def c1857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1857tll c1857tlr
noncomputable def c1857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfc0eff37c02303bcce
noncomputable def c1857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1857trl c1857trr
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1857t⟩
theorem c1857tll_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tll.values = true := by
  decide +kernel
theorem c1857tlr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tlr.values = true := by
  decide +kernel
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1857tll c1857tlr (by decide +kernel) c1857tll_closed c1857tlr_closed
theorem c1857trl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trl.values = true := by
  decide +kernel
theorem c1857trr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trr.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1857trl c1857trr (by decide +kernel) c1857trl_closed c1857trr_closed
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 16077197217
noncomputable def c1858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c703130c40f1f3c0ff000c0c3033c3ff0
noncomputable def c1858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34c0df3c4ff1ffc40cd
noncomputable def c1858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1858tll c1858tlr
noncomputable def c1858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffcec0cc333303bc0eff34c02f00bcce
noncomputable def c1858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1858trl c1858trr
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1858t⟩
theorem c1858tll_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tll.values = true := by
  decide +kernel
theorem c1858tlr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tlr.values = true := by
  decide +kernel
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1858tll c1858tlr (by decide +kernel) c1858tll_closed c1858tlr_closed
theorem c1858trl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trl.values = true := by
  decide +kernel
theorem c1858trr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trr.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1858trl c1858trr (by decide +kernel) c1858trl_closed c1858trr_closed
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 16077357217
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf340cd3fc7ff130370cd
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffcec0cc333303bc0e000b002f00bcce
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 16077517217
noncomputable def c1860tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c1860tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34c0df3c4ff1ffc40cd
noncomputable def c1860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1860tll c1860tlr
noncomputable def c1860trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfc0eff37c02303bcce
noncomputable def c1860trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1860tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1860trl c1860trr
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1860t⟩
theorem c1860tll_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tll.values = true := by
  decide +kernel
theorem c1860tlr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tlr.values = true := by
  decide +kernel
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1860tll c1860tlr (by decide +kernel) c1860tll_closed c1860tlr_closed
theorem c1860trl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860trl.values = true := by
  decide +kernel
theorem c1860trr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860trr.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1860trl c1860trr (by decide +kernel) c1860trl_closed c1860trr_closed
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 16077997217
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1f3c0ff000c0c3033c3ff0
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cd3037c0df3c4ff1ffc40cd
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0330ccf333f03bcceff37c02303bfce
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcff0fff0fc33f00ff03f30ff33f
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 16078157217
noncomputable def c1862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34c0df3c4ff1ffc40cd
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1862tll c1862tlr
noncomputable def c1862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfc0eff37c02303bcce
noncomputable def c1862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1862t⟩
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tll.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862trl.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862trr.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 16078317217
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1f3c0ff000c0c3033c3ff0
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd30340cdf3c4ff1ffc70cd
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f33bfcef008c0ef03b033
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33fc0fcc3ff0ff33f
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 16078637217
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf334c0df3c4ff1ffc40cd
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffcec0cc333303bc0e3f37fcdf0cbcce
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 16078797217
noncomputable def c1865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1f3c0ff000c0c3033c3ff0
noncomputable def c1865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34c0df3c4ff1ffc40cd
noncomputable def c1865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1865tll c1865tlr
noncomputable def c1865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfc0eff37c32303bcce
noncomputable def c1865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1865trl c1865trr
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1865t⟩
theorem c1865tll_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tll.values = true := by
  decide +kernel
theorem c1865tlr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tlr.values = true := by
  decide +kernel
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1865tll c1865tlr (by decide +kernel) c1865tll_closed c1865tlr_closed
theorem c1865trl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865trl.values = true := by
  decide +kernel
theorem c1865trr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865trr.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1865trl c1865trr (by decide +kernel) c1865trl_closed c1865trr_closed
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 16078957217
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34c0df3c4ff1ffc40cd
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfc0eff37c32303bcce
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 16079117217
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cd30340cdf3c4ff1ffc70cd
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf033f0cc333f03bcceff37c32303bfce
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 16079597217
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cd3fc7ff130370cd
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfc0eff37c32303bcce
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 16079757217
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf340cd3fc7ff130370cd
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330cccccef0c8c0ef03bcce
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 16079917217
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4c31f0c40f1f3c0ff000c0c3033c3ff0
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cdf0340cd3fc7ff130370cd
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3300fc333ccccf33f33bfcef0c8c0ef03b033
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff0ff33ffcffccfcf3f30ffc3f0cfff3f
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 17357197217
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333700d03c70f10337cf03fc3c3000c0c3033c3ff0
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f0ccf3333cccc0ec0cccc2cf34fcd3f08c33
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 17357357217
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08c0233080020f373cd3f37002
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330ccf3ce303b0ce3338fce
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 17357517217
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f34c020f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f3ccf03fccff0330ccccce3f08c0e3f3b333
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 17358797217
noncomputable def c1874tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff0f0c7cf000c0c3033c0ff0
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ccdf0340cdc3343cd
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1874tll c1874tlr
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3ffcccc3f0cff333c0cc333ffc8cf2f3c8ff23038f33
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1874t⟩
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tll.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tlr.values = true := by
  decide +kernel
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 17358957217
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c8cf2f3cbfcd0f373cd3f34c32
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfcce303bc0e3338fce
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffff3fc3ff33ffccf03f0cfcf3f
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 17359117217
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbc3233cbcf23f37fcdf3343cdcf34c32
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1876tll c1876tlr
noncomputable def c1876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf033f0cc333f338fce303bc0e333bfce
noncomputable def c1876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0fff3ff3ffccfcf3fc0ffc3f0cfff3f
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876trl.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876trr.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 17359757217
noncomputable def c1877tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ff003c7cf000c0c3033c0ff0
noncomputable def c1877tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cf23fc8fcdc3343cdcf34c32
noncomputable def c1877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1877tll c1877tlr
noncomputable def c1877trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0330ccf3cec338cce0f38fce
noncomputable def c1877trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c1877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1877trl c1877trr
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1877t⟩
theorem c1877tll_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tll.values = true := by
  decide +kernel
theorem c1877tlr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tlr.values = true := by
  decide +kernel
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1877tll c1877tlr (by decide +kernel) c1877tll_closed c1877tlr_closed
theorem c1877trl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877trl.values = true := by
  decide +kernel
theorem c1877trr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877trr.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1877trl c1877trr (by decide +kernel) c1877trl_closed c1877trr_closed
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 17359917217
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23f34c320f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff3ccc333ccccfce3038ccec0cf03f
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 18636877477
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd0c03833cd30337c0cd3cf34f0fcfc3f0f0f0000c33030fc3c000f1
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcffff3ffcfcc0f3f0fcfff3330cfcc3333300cfc0333ccccf3f3
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 21196877217
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c0cd0cfc03ff0003c40cf00f3c030f0000c330303c3c0fcf0
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cfc333303cccc03f0c3383cce0cf340fcd0c038c033
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 22476877277
noncomputable def c1881tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x81721b00000355c172196c00000d5703d98170000d5215196605c00035485400015b00000355c001605c00000c8545cf8170000032151720a1c0000003000000000000000c00014a1c0000003002198070000000c0056605c000354854
noncomputable def c1881tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x56605c355c4cf213d98170d57133c8572198000000dc1d0058170d57133c8573e05c355c4cf210000000d5713140400052800000dc1d3e05d10000d555c1981744000355570000000000003140605c82800000dc1d
noncomputable def c1881tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 396726060415538544) c1881tlll c1881tllr
noncomputable def c1881tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x581720000355c6d3e05c80000d571b4f6605c00d555c456598170035557114000014000355c6d005817003555711573e05c00d555c451605c800000d64a4f817200000359296605c800000d64a456605c00d555c45
noncomputable def c1881tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x565965555c7d9813d965955571f660605cf65555c7d98100565955571f660573d965555c7d9813e05cf55571f660598173d555c7d9818172190000d571b4000015555c7d9811605cf55571f6604000565555c7d981
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1837875467272936557) c1881tlrl c1881tlrr
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1830156635088408353) c1881tll c1881tlr
noncomputable def c1881trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x8173d90d555c81f801596435557207e6605cf00355c813998172000000ca560001590d555c81f800001400d57204e1605cf00355c8138f81720000000a0e0000050000002838581720000000a0e81721900000080d8f8173c00d57204e
noncomputable def c1881trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x173e05c00d57112315981700355c448e05c828000000d0f00000000355c4c5c01605c00d57112300014a0000001c0e05c8280000007031596590d555c81f8f6596435557207e6596590d555c81f9721980000000703
noncomputable def c1881trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1674659852390441086) c1881trll c1881trlr
noncomputable def c1881trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x565980355571f5f3d96600d555c7d7e05cf80355571f5f0056600d555c7d7d73d980355571f5f3e05c80000dc6cad981720000371b2b65981700355c448c000014000371b2b1605c80000dc6cac000580355571f5f
noncomputable def c1881trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x196598000d5557738172190000dc6e0d73d98000d5557731596600035555dccf6598000d5557730001600000d55dce05cf800003557731605c800355c4d9cf8172000d5713676605c800355c4d9c01598000d555773
noncomputable def c1881trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1830035963680071519) c1881trrl c1881trrr
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1109580680609075491) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1830034116851521921) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 6 0xd555c00355c0035550000d5000003000000), (unpackWindows 31 4 6 0x6596603d96601596605cf6605c86600056608173e00001606596593d96591596595cf6590056598173d98172190001596598173d98171598175cf8170058176605cf3e05cf1605cf81720a00014a6605c83e05c81605c8000005000000), c1881t⟩
theorem c1881tlll_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tlll.values = true := by
  decide +kernel
theorem c1881tllr_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tllr.values = true := by
  decide +kernel
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 396726060415538544) c1881tlll c1881tllr (by decide +kernel) c1881tlll_closed c1881tllr_closed
theorem c1881tlrl_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tlrl.values = true := by
  decide +kernel
theorem c1881tlrr_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tlrr.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1837875467272936557) c1881tlrl c1881tlrr (by decide +kernel) c1881tlrl_closed c1881tlrr_closed
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1830156635088408353) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trll_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881trll.values = true := by
  decide +kernel
theorem c1881trlr_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881trlr.values = true := by
  decide +kernel
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1674659852390441086) c1881trll c1881trlr (by decide +kernel) c1881trll_closed c1881trlr_closed
theorem c1881trrl_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881trrl.values = true := by
  decide +kernel
theorem c1881trrr_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881trrr.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1830035963680071519) c1881trrl c1881trrr (by decide +kernel) c1881trrl_closed c1881trrr_closed
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1109580680609075491) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 3) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1830034116851521921) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
