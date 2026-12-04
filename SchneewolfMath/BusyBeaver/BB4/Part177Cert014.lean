import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1816M : Machine 4 := unpackMachine4 6316165597
noncomputable def c1816tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c730fc3c3f3f0fc30fc3c3f0000c003f0c0fc030fc
noncomputable def c1816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03cbfff13c0cbf0320ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c1816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1816tll c1816tlr
noncomputable def c1816trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000f0033ff3fe000cc000f0cffb33fefc0f8f0fefc3f8f3fe
noncomputable def c1816trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfc0f3cc3cf3033fc0cf00f3fc3cf
noncomputable def c1816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c1816trl c1816trr
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1816t⟩
theorem c1816tll_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tll.values = true := by
  decide +kernel
theorem c1816tlr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tlr.values = true := by
  decide +kernel
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1816tll c1816tlr (by decide +kernel) c1816tll_closed c1816tlr_closed
theorem c1816trl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trl.values = true := by
  decide +kernel
theorem c1816trr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trr.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c1816trl c1816trr (by decide +kernel) c1816trl_closed c1816trr_closed
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 7724165597
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83cff3cbff230f80f1f0c8cfc00c03303ff3f32
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 9068165597
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf33c8ff230f833103c4cfc00c00fc0ff3c32
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 9260165597
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3fc8c3e0f0c0f1f0c83fc00c0cfc0cc4cf2
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 9388165597
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c833103c43fc00c033033f0ffc
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0f0fff233cbcf23fc8c3e
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 9452165597
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3ccf23fc8c3e0cc40f100c0cfc0ff3c32
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 9580165597
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c7c32fcc8ffc00c0cfc0ff0331
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3030f0cf3e3fcbff230f8003
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 9708165597
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf33c8ff230f833103c43fc00c0cfc3ff3c32
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 10220165597
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3ccf23fc8c3e0cc40f100c0cfc0ff3c32
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 10348165597
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2f0c80f10fc43323ff3cfc0ff00fc00c00f033f3ffc
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0cffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 10476165597
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffff83fe3ff83c333fbf3e03f833e30fbc3e3cfbcfe
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 10540165597
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf033fffe0f0c3cff3fbf3e33f833e30fbc3e3cf8ffe
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 10668165597
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2f0c80f10fc43323ff3cfc0ff00f000c033033f3ffc
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0cffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 10732165597
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2f0c80f10fc4332fff03fc3ff0cfc00c00f0f3f0331
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0cffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 10796165597
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0cffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 10860165597
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf0c0fffe000c3c3f3fbf3e33f833e30fbc3e3cf8ffe
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 10988165597
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0fccffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 11116165597
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0fccffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 11180165597
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe0fcc3cff3fbf3e33f833e30fbc3e3cf8ffe
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 11308165597
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2f0c80f10fc43323ff3cfc0ff03f000c00f033f3ffc
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0fccffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 11372165597
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0fccffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 11436165597
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2f0c80f10fc43323ff3cfc0ff03f000c00f033f3ffc
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffffbcfe3ff83f3fcf833e3cf8c3e3fcbff2f0f8cfe
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 11500165597
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20cc83f1f0cbf32fff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0fccffefff83cf33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 11756165597
noncomputable def c1839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c00f00fc3cfc
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f2ffc80f2f0c8332fccbcf2
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1839tll c1839tlr
noncomputable def c1839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fffe000fcfe3cfbf3e33f8ffe
noncomputable def c1839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tll.values = true := by
  decide +kernel
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tlr.values = true := by
  decide +kernel
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trl.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trr.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 11948165597
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cfffc8c3e3cfbc32fcc8ffc00c0cfc03c7cf2
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 12012165597
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c833103c4c320ff0ffc00c00fc33f0031
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf3e0c0c3c33fcbff2fcc8cf2f3c8c3e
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
noncomputable def c1842M : Machine 4 := unpackMachine4 12076165597
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf2f0cbf32ffc83f1fff00f1f3f003003c0cfc3ff0032
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0030c0cffe33fbcfefff8c0f
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 12332165597
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2f0c8cf13fc7f323cc7ffc30c7cfc00c0cfc3ff00f1
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0330ccfcfe3cfbf3efff8c0f
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 12588165597
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3ef3cbc32fccbff203c4ffcfff0cfc00c00f0f3f03f1
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0330cccffe33fbcfefff8c0f
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 12652165597
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3cfffc8c3e3cfbc32fcc8ffc00c0cfc03c7cf2
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 12716165597
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf2fcc80f2ffc83f1fff00f1f3f00300fc0cfc3ff3c32
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0330cccffe33fbcfefff8c0f
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 14124165597
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83ff03c403033f3c32
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 15404197597
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfffc3230fb03f03c70f100c0cfc30c4ccd
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 15404237597
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0cfcf3f0cf1
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f30fbc3e0cfff3f
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 15404253597
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0c8c3ef3fccfd03c7c3d33f0030f0c3c3cf3f3cfd
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 15404261597
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ef3f7c320ffc0f1f0f7cfc00c0cfcf0c4cfd
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 15404269597
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fbc3e0ffccfdf3f7cfc00c0cfc03c7c32
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 15404277597
noncomputable def c1853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff0c8c3e0ffc0f133f7cfc00c0cfcf0c7cfd
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  decide +kernel
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 15404301597
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c0cfcf3f0cfd
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3fffcfe30fbc3e33f8ffe
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 15404309597
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdf0c80f100c0cfcf3f0cfd
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 15404317597
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0c8c3e03c403033f0cfd
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 16684165597
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0fffc3230fbcfc00c0cfc03c7c3e
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 18348165597
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f1f0c8cfc00c0c3cf0f3cfc
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 18476165597
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0fbc3230fbcfc00c0cfc03c7c03
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 18732165597
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 18988165597
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3230fbcfc00c0cfc03c7c33
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 19116165597
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfe30fbc3e03c403033f3cfcf0cbcfe
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 20588165597
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcffff3f8ffe30fbc3e33fbffe
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 20716165597
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3230fbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 20780165597
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff3ffbffef0f8cfef3f83c3
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 20908165597
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c83f1fff00f1f0cbcfc0ff03f000c033033f0ffc
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30ffccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 20972165597
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0cbffc0cc40f1f3f03fc00c03f033f0ffc
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0f0c3ff33fbcfe3fc8c3ef0f8ffe
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 21036165597
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332fcc83f1fff00f1f0cbcfc0ff03f000c00f033f0ffc
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c33ffbffe0ffff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 21100165597
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc3203c43f1fcc83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c3000c3030fffcfe3ffbf3ef0f8f3e33fbffe
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 21228165597
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 21356165597
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 21420165597
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff3ffbffef0f8cfef3f83f3
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 21548165597
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 21612165597
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 21676165597
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffff3f8ffe30fbc3e33fbffe
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 21740165597
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 21804189597
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff37c32cf37ff10f34fcdcfc70f10fc7cfc00c0cfc03c4ff1
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3ffbffecfffcfe0ffb0fef0f80fe33fb3fe
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 21804197597
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcdf0cbff10f34fcd03c43f100c0cfcf3f0ff1
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff3ffbffef0f8cfef3f80ff
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 21804253597
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43f10ff4ffd3ff3ffc00c0cfcf3f00f1
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3fffcfe30fbc3e33f8ffe
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 21804261597
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfdf0c40f100c0cfcf3f03f1
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 21804269597
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320ff4ffdfff40f100c0cfcf3f03f1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 21804277597
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ffdfff7c3203c43f100c0cfcf3f03fd
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe33fbcfe3ff8cff
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 21804301597
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320ff4ffdfff40f100c0cfcf3f03f1
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 21804309597
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffdf3f00f100c03f033f03f1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe30fbc3e33f8ffe
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 21804317597
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e5e79deb940005ead281000a79deb94b979e77ae57e56001e71000000032810000000060000280079a42e56001e7100001e6d281
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5bd72d9f95800089e000a03cf2d8002cef5cb6cae20000e08002800048e2e5f7adeb95f97deb7ae501520000e08b95800089e
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770407141) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e5f5bd7379f9780f3cde2e5f3bd7379f97cef5cde01737addf5b2fcdeb77d6cbf2001d73805c9e777d6cbf279ddf58b9780f3cde
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcd6f5bbf01733bd6eff2fccef5bbf01735bd6efc05c80f3baf000003cda5c0004ef569700015bd5a5f2fc80f3baf
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171062934750) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830309838) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adcf3bd6f59dea03cc0038000), (unpackWindows 8 3 5 0xcbf202e5f97972f7e565cac0028000), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770407141) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171062934750) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830309838) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 23084165597
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc7c320fcbcfc00c03f033f00f1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 24748165597
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3ef3cbff23cf80f1f0c8cfc00c03303ff3f32
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 24812165597
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30ffccf23fc8c3e0cc40f100c0cfc0ff3c32
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 24876165597
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20fc7c320cc8ffcfff0cfc00c00f0f3f00f1
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30ffccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 25388165597
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f1f0cbcfc00c03f033f00f1
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffe33fbcfe3ff83f3
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 25452165597
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffffef3f8ffe0fcfc3ef0c8c3e03c403033f3cfc0fc4cfe
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 25516165597
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc7c320fcbcfc00c03f033f00f1
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffe33fbcfe3ff83f3
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 1068333297
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc700c00c00f0c3c00f1
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfef3f8c3e3337ccdf0cbc3e
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 1196333297
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdcfc4ff1ffc70f100c300c03c43f1
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfef3f8c3ef0c80f2c3cbc3e
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 428333397
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f0c8c3e000c0f100c000cc030ccd
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 428333597
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3f33fc03c433c00c0330c0f333c
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33cf80c3330fff2f0cbf32f3c8c3e
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 108373297
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c8c3e000c0f100c000c0c30ccd
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 620373297
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c0c0c33cfbff230f8003fcc8fcdf0c80f100c030c3337cf2
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 1260373297
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3e03ccccd00c030c03c7c32
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 108373397
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000fff2fccbcf230f8ccd3f3430c00c033003c7c32
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 172373397
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd00c433100c03300c300f1
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff230f8f3e33cbcf2f0c8f32fcc8ff2
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 236373397
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf8003ffcbf32f3c8c3ef0c8fcd00c80f100c030c3334332
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 428373397
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8003f3cbff230f8fcdf0c80f100c030c3337f32
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 492373397
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340cd333403100c03300c300f1
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cfbcf2f0c8f32fccbff2
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 556373397
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000fff2fccbcf230f8fcd00c80f100c030c3337c32
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 620373397
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8003f3cbff230f8fcdf0c80f100c030c3337f32
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 748373397
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cfbcf2f0cbf32ffc8ccd03c40cd3cc003030c03300c30fcd
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 812373397
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf8033ffcbf32f3c8c3e3f340f13334c3100c030c3cc7c32
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 876373397
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cfbcf23ccbf32ffc8c323334fcd03c40300cc030c0337c32
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 1132373397
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8033f3cbff230f8fcdf0c80f100c030c3337f32
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 1260373397
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cfbff230f8033fcc8fcdf0c80f100c030c3337cf2
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 108373497
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f0f8c03330fc32f3c4ccdf334c3e
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 748373497
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330fbccdf0cbc3303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 108373597
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030fff2fccbcf230f8ccd3f3433c00c003c03c7c32
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 172373597
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c3ffcbf32f3c8c3e3f3430d33340f100c033c0037c32
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 236373597
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83cd3f34c3203c40cd00c03300cf0ccd
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3e0cf8f3e3fcbff2fcc8cf2f3c803e
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 428373597
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030fff2fccbcf230f8ccd3f3433c00c033003c7c32
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 492373597
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccd0f3433100c03300cf00f1
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf8ff2fcc8cf2f3cbff2
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 556373597
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030fff2fccbcf230f8fcdf0c80f100c033c3334332
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 620373597
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c33cfbff230f8003fcc8fcdf0c80f100c033c3337cf2
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 812373597
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3ef3cbc32fccbff23334c0d3c3433c00c003c03c4fcd
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 876373597
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f3f3cbff230f8fcdf0c80f100c033c3337f32
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 1260373597
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc3ef3cbff23cf8fcdf0c80f100c033c3337f32
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 1324397217
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334ff1ffc40f100c00f0c3c03f1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0c8c3ef0fbcfe
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 2604397217
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f830f333403003c7c32
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 3884397217
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf334ff100c00f10fc7ff1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfec3c8c3ef0fbcfe
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 5548397217
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3cfbff230f80c3fcc8fcdf0c80f100c03303337cf2
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 6188397217
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3cbfcd0f34fcdf0c8ccd03c43f13fc003003c03f0ffc3ccd
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0fcc0f3c3cf3f3fffbcfe3ffbf3ef0f8f3e33f8333
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 7724397217
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0c3fcf2ffc8c3e3f37c3200c00f13337f32
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 9388397217
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0fff2fccbcf230fbc323f34c32033403000c40f13334f32
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 10028397217
noncomputable def c1931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d30340f100c00f000c43f1
noncomputable def c1931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc323ccbfcd3337ccd3f34c32
noncomputable def c1931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1931tll c1931tlr
noncomputable def c1931trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfef3f8f3effc8c3ef0fbf3e
noncomputable def c1931trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f00cc333003fc0f
noncomputable def c1931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1931trl c1931trr
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1931t⟩
theorem c1931tll_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tll.values = true := by
  decide +kernel
theorem c1931tlr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tlr.values = true := by
  decide +kernel
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1931tll c1931tlr (by decide +kernel) c1931tll_closed c1931tlr_closed
theorem c1931trl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931trl.values = true := by
  decide +kernel
theorem c1931trr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931trr.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1931trl c1931trr (by decide +kernel) c1931trl_closed c1931trr_closed
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 10284397217
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf830ff3cbff230f8032f0c8ccd00c00f13f37f32
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 11948397217
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30fffc8c3e3cfbc32fcc8ccd00c00f13f37cf2
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 12588397217
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf32ff37c32f3c8ccdf3340f100c00f00fc4fcd
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3cffefff8cfe3cfbf3ef3f8033
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 14508397217
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf8303ffcbf32f3c8c3e3f34ccd0f34ff000c0cf003c7c32
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 15148397217
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff37c320f34ccdf334fcd03c4ff0ffc0cf000c00f0f3c03f1
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cccffefff833f33f8f3efcf8c3ef3cbff2f0fbcfe
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 15340397217
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83cd3f340f100c0cf03fc0ccd
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fccf3ef3cbff230f8333
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 15404397217
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30fbc3e0cfcccdf334cf100c00f1f3c7c32
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 17068397217
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf8303ffcbcf23fc8c3efcc8fcdf0c8ccd00c00f10f34cf2
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 17708397217
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbc323f37fcdfcc8ccdf3340f100c00f00fc43cd
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 20524397237
noncomputable def c1941tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x18ce00078e062ec7c6d8b2cbb1f1b62cb3187c6d8b00c61f1b62c63187c6d8b17661f1b62c5d967c6ec918c59f1bb24b3167c6ec900004f1b614000000006000001f0f18003167c6ec900061f1b62c
noncomputable def c1941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x169a8007c5562d2001f156cb48007c550001878ca040061e78e6c0000000ca040028007c2562ec03e39b2cc600f8e6c5d9803e39b00c600f8e6c5db8001e3800ce00f38e0631803e39b2cbb00f8e6c
noncomputable def c1941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3078954711264) c1941tll c1941tlr
noncomputable def c1941trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x169a8000a9e62d20002a7acb48000a9e000a000123969a80003824d6a0000e080029f0f48e015203cf1f6cbb00f15f1001879c57c576600f15f1631803c57c6cc600f15f162ec03c57c40548000382
noncomputable def c1941trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62d203e375ecb480f8dd75d9603e369d8c580f8da7b31603e369c0029e78da7000003e1e5d8b48007ace2a7e001e78976580074c66316001d31acc580074c6031603cd3180c580f8da7
noncomputable def c1941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683815870) c1941trl c1941trr
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53151208945) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf3c00f801e67c3c0038000), (unpackWindows 17 3 5 0x597662ecb4d5766598c631806300062ecbb316c62c0c5d96962d202a40028000), c1941t⟩
theorem c1941tll_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tll.values = true := by
  decide +kernel
theorem c1941tlr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tlr.values = true := by
  decide +kernel
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3078954711264) c1941tll c1941tlr (by decide +kernel) c1941tll_closed c1941tlr_closed
theorem c1941trl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trl.values = true := by
  decide +kernel
theorem c1941trr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trr.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683815870) c1941trl c1941trr (by decide +kernel) c1941trl_closed c1941trr_closed
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53151208945) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 20524397297
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cbf0f23cf34ffcd3c0c803f10c3340ccc000c00cf0003c4f0cd
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0f3f8033f0ccfcf33e3fcf8303efcfcbfff23c0f830fe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 20524397337
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ccc0330ccc03c4f0cf03030c00300300cc00f03033f0c
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 20524397377
noncomputable def c1944tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33403f10c33400f1000c00cf0033300cf1
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c803323c3c8f0323cf343fcd3ff37f032
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1944tll c1944tlr
noncomputable def c1944trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf8303e3c0f8fff2ff3c8f3f2fcfcbfff2
noncomputable def c1944trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc3cfe0fcf8ff3e0c3f8033f
noncomputable def c1944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1944trl c1944trr
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1944t⟩
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  decide +kernel
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944trl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trl.values = true := by
  decide +kernel
theorem c1944trr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trr.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1944trl c1944trr (by decide +kernel) c1944trl_closed c1944trr_closed
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 20524397437
noncomputable def c1945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343f13337cfcfcf00fc33f00f1
noncomputable def c1945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1945tll c1945tlr
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945tll_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tll.values = true := by
  decide +kernel
theorem c1945tlr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tlr.values = true := by
  decide +kernel
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1945tll c1945tlr (by decide +kernel) c1945tll_closed c1945tlr_closed
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 20524397457
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8fcdff34ccd3c37f0df334c0d03c43f133f003003c00fcf3f3c0d
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff803ff0ffcfefcf8cfef0fbcf2ffc8c3e3cf8ffe
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 20524397477
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fcc8fcd3337ccdff37cfc03c40fc00c00f033f03f1
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 20524397497
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf2ff37ccd3f37c320fc7cfc03c40fc00c00f033f0ccd
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ffff8c3f0cfccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 20524397537
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcd0fc7ffc03c4ccd0ff0cfcf3f03f000c00f003f0ffc
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffffbcfe3ff833ffcfbc3e3cfbff2fccbcf230f8cfe
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 20524397557
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cbf0f23cf34ffcd3c0c803f10c3340cfc000c00cf0003c4f0cd
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc30fe0f3f8033f3c0f8f33efcfcbfff20c0f8ff3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 20524397577
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf2ff37ccd3f37c320fc7cfc03c40fc00c00f033f0ccd
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffffe0ff8ffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 21804397217
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0cffcf2ffc8c3e3f37c3200c00f13337f32
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 23084397217
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff2f0cbf3203cbccd3f343f100c00f13337fcd
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcffefff833f03f8cfef0f8f3efcfbcfe
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 24748397217
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcc3ef3cbff23cf8fcdf0c80f100c03303337f32
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 25388397217
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3ef3cbc32fccbff23f34ccdf3340f100c03f00fc7fcd
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc0f30fccffe33fbcfefff8f3f
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 7724437397
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e003ccfd00c0c0c03c7c32
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 7724437597
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033cf3ef3c8c3ef03fc3233f4ffd3cf00300cc0c3c03c7f32
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 11948437217
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303fc3200c00f133f4c3e
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 12588437217
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3e33f800ff0c8cfdf3f40f100c00f00fc4c3e
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 24748437217
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8cfd00c033003c4ffd
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3cf83c3f0fccff
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 25388437217
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3230fbc3e0fc4cfd00c03f003c7cfd
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffe0fcccff
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 428453397
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8303f3cbff230f8ffdf0c80f100c03cc33f7f32
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 556453397
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c0fff2fccbcf230f8ffd00c80f100c03cc33f7c32
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 620453397
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cc3ef3cbff23cf8ffdf0c80f100c03cc33f7f32
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 1132453397
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8333f3cbff230f8ffdf0c80f100c03cc33f7f32
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 1260453397
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cfbff230f8333fcc8ffdf0c80f100c03cc33f7cf2
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 108453597
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3230f80f100c00fc0ff0cfd
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 428453597
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0fff2fccbcf230f8cfd3ff43fc00c033003c7c32
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 556453597
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0fff2fccbcf230f8ffdf0c80f100c03fc33f4332
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 620453597
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33cfbff230f8003fcc8ffdf0c80f100c03fc33f7cf2
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 812453597
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc3230f8cfd00c03fc03c4ffd
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 1260453597
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0c8c3e03c40300ff0cfd
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 1324477237
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3230f80f100c000c0330cfd
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 1324477297
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e003ccfd00c00cc03c7c32
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 1324477337
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83cfffcbf32f3c8c3e3ff40f133f40cc00c03300f33c32
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 1324477377
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83cfffcbf32f3c8c3ef0c8cfd3ff43cc00c00cc03c4332
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 1324477437
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f7c3230f80fc00c3c3030f00f1
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 1324477457
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfdf0c8c3e30c40f100c003c03f0c3d
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 1324477477
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cff0c8c3e03c403003f0cfd
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 1324477497
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ff0c8c3ef0f83cf
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
