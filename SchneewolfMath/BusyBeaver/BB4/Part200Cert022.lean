import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1814M : Machine 4 := unpackMachine4 2051159237
noncomputable def c1814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cc003c403ccc0f30c3ccf003000cc000c300300003300cc
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f2ccff4f3fd303c7c0f10cff7f3fd
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1814tll c1814tlr
noncomputable def c1814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3ccfc8f3f2fcfc8cff3
noncomputable def c1814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3c33ff0cf03f3fcfcf
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1814t⟩
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tll.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlr.values = true := by
  decide +kernel
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trl.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trr.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 2051159477
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c803f2ccff7f3fd0c0c800f1c03c7003c000c0003cf00f033fd
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c00cfc033fc0cff3fccfff3f0fc80ff3c3fcffff3
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 2051159537
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c03f203fcc00f1000c0f0f0f00f033fd
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 2051159577
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd0fff7cffc03ff0cffc003c403fc30ff0c0fc000c3c03cf03f3c3fc
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf3ff3cf3cf3c33c33cf03f3c3ff23ffc8f3f200fc833f203fc80ff3
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 4662359217
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33fc03e03fcc33fd000c0f0f0003c403f2
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 8451159257
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c73f13c3303100c03303033331
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3c3f333c83f23fcbc0f
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 8451159337
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fc83f3fc3c0f133f4c0c00c000c3c30ffd
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 8451159397
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fcc00ffc3ccfd3ff4f0c00c0c0c03c43f2
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 8451159437
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0fccffd0fcbc0f03c4c3c3cf3cf000c3c30ffc0cfd
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8451159477
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8cfd3ff7c320cf0f3c00c033030f00f1
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0f0fc8ff2ffcbf0f
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 8451159537
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fccffd0fcbc0f0fc40fc03c4c3c00c03f03cf0cfd
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 8451159557
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f0fccc0f3c3cffd03f4cfd3cf003000f0c3c03c43f2
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 8451159597
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcffc3c3f3f03c0cf3ff40f133f4c3c00c03303cf03f2
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 11046359217
noncomputable def c1827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0fccc3e3cfbc0f3ff40f133f7cf000c3c30ffc03f2
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  decide +kernel
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 12310359217
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce33f4ffd0fc8f3100c033030c40f1
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 12342359217
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc4cfd3ff4f3100c03f030c40f1
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 14851159337
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f3f0fff3f3ff7ffd03c4cfdf3f43f2
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 14851159397
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7fcc03c4cfdffc3c0c00c3c30f3c3ccc
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ffff43f20fcfc3f
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 14851159437
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fccffd0fcbc3f33f7ffc03c7c3c00c3c30f3f3cfd
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 14851159477
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff00fc80ff33c3fc33fd000c3f03c003c7f032
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 14851159537
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fcffd0fc4cfdf3f43f2
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 14851159557
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffdfff43f333f7ffc03c7c3c00c3c30f3f3cfd
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 14851159597
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fc83f333ffcfd03c4cfdf3f0030f0c3c3cfff0ffd
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 17446359217
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc0ff300fcbf03efc0fff0fd0cff400f1000c3f0303c3f7f032
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 21251159237
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fd0cff400f1c03c733fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcfff30ffcf3ff3fffcf0ff333fcfc3f2c0fc8c3f203fcfcff3
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 21251159297
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03c43f133f4ccc0f303f000c0cf03fc0fcc
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ff0fcf03ff0fccff
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 21251159337
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f0fc83f3fcfc0f133f4ccc00c030c3f30ffd
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 21251159397
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fc3f20fcc33f33f40f10fc4ccc00c00f03f30ffd
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 21251159437
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f2f3f4ffd0fcc0f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 21251159497
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f20fcfc3f03c4cfd00c0cfc3ff0ffd
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 21251159537
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fccffd0fcbc3f0fc4ffc03c4cfc00c03f00ff0cfd
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 21251159557
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fc83f333fc3fd0fc4cfd3ff003033f03fc03c4ffd
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 21251159597
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fc3f20fcfcff33f40f10fc4cfc00c03f03ff0ffd
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 22531159217
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fcffd00c00f133f43f2
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 25091159217
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fcccfd00c00f13ff7c3f
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 806375277
noncomputable def c1849tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0303ff0cffc333f0000c330300cfc00ff0
noncomputable def c1849tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc73fcc003c40fcccc33033ccccf303fcc
noncomputable def c1849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1849tll c1849tlr
noncomputable def c1849trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8c03200fc8cffd303f433fd03ff43ffd
noncomputable def c1849trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc30f3cc3cc0ffe303f803fe30ff8cffe
noncomputable def c1849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1849trl c1849trr
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1849t⟩
theorem c1849tll_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tll.values = true := by
  decide +kernel
theorem c1849tlr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tlr.values = true := by
  decide +kernel
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1849tll c1849tlr (by decide +kernel) c1849tll_closed c1849tlr_closed
theorem c1849trl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trl.values = true := by
  decide +kernel
theorem c1849trr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trr.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1849trl c1849trr (by decide +kernel) c1849trl_closed c1849trr_closed
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 2051175297
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00fc80ff30003c00f1000c000cc03f3033fd
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 14851175297
noncomputable def c1851tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b9601e5b0170580796c00000d2d6c9016980796b805a796e5ae01698f2d71405a6dcb5c517058000180000000006026e5800018005a6000dc500000cb5b24
noncomputable def c1851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x120196a74004e5a5a9d5c16dcb619000000032810000dcb4a066e58f2d8645c163cb61926e580038645c1796e5b0000065b96d85c16000e1926e5b72d864
noncomputable def c1851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2673052718784) c1851tll c1851tlr
noncomputable def c1851trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e0800065a538282e0dcb72b400b0f2dccd002cdcb73360b80f2dcadb4dcdcb72b6d370f2dcad72e0000f2b60b80003cad72e03cb72b5cb8372dcad
noncomputable def c1851trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c019675c00b65a59d7b4dd96e56ddcb865b95b782e196e56ded3700795b772e001e56ddcb8000058f0000d29d20ed37000058f82e0000163e0b800795b7
noncomputable def c1851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13268099) c1851trl c1851trr
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107140418733) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7201e5b968f2dcb4a01940018000), (unpackWindows 8 3 5 0x2c0b4e0b83970b4dcb82e6e58000), c1851t⟩
theorem c1851tll_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tll.values = true := by
  decide +kernel
theorem c1851tlr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tlr.values = true := by
  decide +kernel
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2673052718784) c1851tll c1851tlr (by decide +kernel) c1851tll_closed c1851tlr_closed
theorem c1851trl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trl.values = true := by
  decide +kernel
theorem c1851trr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trr.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13268099) c1851trl c1851trr (by decide +kernel) c1851trl_closed c1851trr_closed
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107140418733) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 771175437
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83f3f3f40f133f4ffd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 774375477
noncomputable def c1853tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc0fff00ffcc3ff0cffcc03f0c0fc000c0c030003f3c0fc
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff433fdccff4f3fdc03c430f13fff3fffc003c730f1
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1853tll c1853tlr
noncomputable def c1853trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b03ce30f3bc3ce0c03b300ec0fc8c3f2f0fc803ce
noncomputable def c1853trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1853trl c1853trr
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1853t⟩
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tll.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlr.values = true := by
  decide +kernel
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853trl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trl.values = true := by
  decide +kernel
theorem c1853trr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trr.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1853trl c1853trr (by decide +kernel) c1853trl_closed c1853trr_closed
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 777575477
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40f10fc4ff000c0cf00fc03fc
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f38ffd33f43fdcff43f2
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 3331175497
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40f10fc4ff000c0cf00fc03fc
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cffd33f43fdcff43f2
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 774391437
noncomputable def c1856tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f000fcc03f0c0fc0c0f3303c000c0f030fc0c0f03c
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0c3f730fd3c3f400f100ff303fc30ff300f1
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1856tll c1856tlr
noncomputable def c1856trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cec0f38c3ce0cf38c3f23cff403f2c0fc803ce
noncomputable def c1856trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3fcccff30ffcf3fcec3f38cfce0ff380ff3
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1856t⟩
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tll.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlr.values = true := by
  decide +kernel
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trl.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trr.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 806391237
noncomputable def c1857tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c0cc000c3000c3033033cc
noncomputable def c1857tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8f3fdc03c433fdccff7f3fd
noncomputable def c1857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1857tll c1857tlr
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcffffecfff8fffef3ff80ffec3ff8cffe0fff80ff3
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1857t⟩
theorem c1857tll_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tll.values = true := by
  decide +kernel
theorem c1857tlr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tlr.values = true := by
  decide +kernel
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1857tll c1857tlr (by decide +kernel) c1857tll_closed c1857tlr_closed
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 806391277
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032f00c8f03dfc0f433fdfc03033cc000c3300c3c03000f1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f303fcc30f3cc3ccf0f33c3fbf0fe303f830fecc3f80ffe
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 806391437
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff83f2f3f4ffd0ff80f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 14851199237
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cfdff333cc3f300f1f3330cc333300c00c000c03303cc
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcff3ffcf3ff0fccff2ffc83f23ff7ffdcfcb3f3
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 838247237
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2f033000f1000c3000c3033300f1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 838255257
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2003c700f1000c0c0ccf0333000d
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 838263257
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00370031003c700f130333c0cc000c0c00cf00300031
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33bc3f20c33b30ce00fcb03f2c03c8c0f2f03c8c3f2
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3fcf3803f30cf3b33ce3cf3b03f3
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 838271257
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1f033000f1c03c700cc000c0c03000330c0cc
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c3f2f0fc803f200037000d000cb03f2
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf3cefcf3833cec0f38c3cef0f3b33ce
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 838295257
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff3c003403f200f3800f10c3c400cc000c0c03030330000d
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 838311257
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc0ff300fc8f00e0cf38f0f1c0034c0cc000c3c030003c4c032
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 838343257
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c40031c00c43031f0030c0cc000c0000c30033c0cc
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ce0c338c3f2f0fc800cef03c803f2003cb00f2303cb03f2
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f30cfcc03f3c0fccc3f3ccf38f3ce3c33bf0ce0cf3bf3ce
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cfcff3f303fcfcff3
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 838375257
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc40ff133f30c3cc03f3000f1303300ff033fc003f0000c0c0f030fc003cc
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03fcc33ce00fc80ff203f3b03fd03ff700fdc00f400fd00ff70ffd
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 838391257
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcc33ce3c33bf0ce0cfcfc0f2c00f4c0f2c00c40030f0030c0cc003c403f2
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 838399257
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1f033000f1c03c700cc000c0c03000330c0cc
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cef0fc8300ecc03b03f2000f7003d00fc8c3f2
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3fcf3800f3c03cf33ce30f3bc3ce0cf38f3ce
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 838247277
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000e0cf3b03f230fcbc3f2003c700f1000c0c0ccf033003f2
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 8518247297
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f00f3833ce03fcc00f10c3c400cc000c0c0303033003f2
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 9798247297
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x12396a42a310000c900a01123800a2a313d2a6b87d146b1839c6d0c7cea6b87d1400000030a015f0039c6ca436896a43c546cc0003405c1238c901814000000006004e38000060012380031814368800a3c54672000a78ac
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x186d21544660025215323a186c515446600248051c1e6c9c0001c1e00241851c1e0024515323a00001850e023c4c0000e02784c0000e023cbe6b88b01368839c52796cc000a5681672039c86f17cd66b88b1900008050e02
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7463579627065) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x6080000140f000028712031c30000140f80cc52b913e8ccce439b227cd4e438d368ccc52b913e94f9c4574d68cd852b9ec274f9c4574d64479c4594be80d8197609e8cd8197609e3cbce2980b680d852b9ec280cce439b22
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x94fa1cd6ae36b195cf66db74fa1cd6ae36b1a1cd70cf44794ad5e935f021cd70cf5f015cf66db80d80074e7390f0007384f1c314ad486f1c30a9936434478000262b90f0000262b4478007384f8cd80074e73
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 177807399) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1678496062090) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 7 0x8734e439ae14ad14ace295a9039c2a652151454c9000280072014185000c000), (unpackWindows 23 2 7 0xf4a6721ac65f0253e74fa43c7cea33680d9f358cce0336cc0f2f6c9cda2447861b123870c0024000), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7463579627065) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 177807399) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1678496062090) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 21318247297
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc40ff133f30c3cc03f3000f1303300ff033fc003f0000c0c0f030fc003cc
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ff003ff00ffc0ffc3fce03fcc33ce00fc80ff203f3b003f
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 22598247297
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8c3f103fc4cff133f3000f1000c0c0cc30f30c0f1
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc0ffc0fff0ff380ff303fc83ff20cf3b003f
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 838255337
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03373cc03c43f2cc3300c0c30f3000c0c3000330cc
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 838263337
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331c3333cc00c700c00c0c303cc330c
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce3f380cd0fc400d0c340f2
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 838271337
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc0fc300ccc30f3000c0c300cc00f0
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c38cce3f383f203c43f1033400e
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 838295337
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc80f10334ccec33300ccc3033000c0c303cc33cc
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 838303337
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03c80f103343f2cf3330cc330f3000c0c30c030331
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 838311337
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc0f3330ccfc300c03333303cc0c3000c30300cc30f0
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3ce3c38cce3f383320fc8ff103c4cf10334c0e
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 838335337
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f380fdcf300f10fc8f0c303330c003003030c0f30c0330cc
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 838343337
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f31c3333ccf0c700c00c0c303cc330c
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce3f38f3df3c7ff130f40fd
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 838351337
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cccfc300ccc333303cc0c3000c30300cc30f0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f33c38cce0f380fd0fc8cf1cf300f13fc4c0e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 838375337
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03f40f10fc43f2c33300ccc30f3000c0c300fc33cc
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 838383337
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83f103f4ccecf3330cc330f3000c0c30c0300f1
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 838391337
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fcc3f203c40fd333b30cc330f3000c0c30c0333cc
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 838399337
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fcc3f203c40fd333b30cc330f3000c0c30c0333cc
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 838247357
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70cccf3030c00c000cc03330c
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383f23cc40f103c80ce
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 8518247377
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf3338f320fc8fce03c70cccf3300c00c0330cc30c32
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 9798247377
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f383f30fc8f3203c8cce03c73cc0cc730c00c300cc330c32
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 21318247377
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f383f30fc8c323cc8cce03c70cccf3300c00c03f0cc303f1
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 22598247377
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff3338f320fc8fce0fc73cc03c730c00c300cc330c32
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 8518247397
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3203c4c32f0cb30cc33300c00c03300c333cc
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf330fcc0cf3f380330fcbff23338c33
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 21318247397
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c80f10fc7c32c3303cc00c03f0c0333cc
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf330fcccff3f38c333fcbff23338333
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 838255437
noncomputable def c1896tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3003c300f0f030000c03030cc0c0003c
noncomputable def c1896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c0cdf033400cdf03f000f1c03c700cd
noncomputable def c1896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1896tll c1896tlr
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3ceccf38f3cef0fc803f2c0fc8c3f20cf380ff3
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1896t⟩
theorem c1896tll_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tll.values = true := by
  decide +kernel
theorem c1896tlr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tlr.values = true := by
  decide +kernel
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1896tll c1896tlr (by decide +kernel) c1896tll_closed c1896tlr_closed
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 838263437
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1f03f00031c00c7c03ccc0f0f030000c33030300f0c0fc
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc8c3f2303cbc0f200fcb30cd003cbc0cd30034c0cd0c33700f2
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f3fcf3803f3c0fcc33ceccf38f0ce0c33b30cefc338f3ce
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3ccfccf3f3fcfcccff3
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 838295437
noncomputable def c1898tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f300fcc33f3000cc03330000c0f030fc0c33330
noncomputable def c1898tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ff3c033f0ccfc33cf03c3c3f0f00f3c0fcf0
noncomputable def c1898tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c1898tlll c1898tllr
noncomputable def c1898tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c3c0f3f03c00cf3fff00ffc33ff03ffc3303c
noncomputable def c1898tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c0fcf33f3c3fcf00f3ccccf0f33cfccf0cf3c
noncomputable def c1898tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1898tlrl c1898tlrr
noncomputable def c1898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1898tll c1898tlr
noncomputable def c1898trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fc3f3f3fcfc30ff0ccfccc3f0f0fcfc3f33cfc
noncomputable def c1898trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd003c40cf10c334fffcfcff0cffccfff3fffc
noncomputable def c1898trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1898trll c1898trlr
noncomputable def c1898trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3403cdfc3340ccd33334c3cd
noncomputable def c1898trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc833ce0ff38ffcd33f343fcdcff37ffcd
noncomputable def c1898trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1898trrl c1898trrr
noncomputable def c1898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1898trl c1898trr
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c1898t⟩
theorem c1898tlll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlll.values = true := by
  decide +kernel
theorem c1898tllr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tllr.values = true := by
  decide +kernel
theorem c1898tll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c1898tlll c1898tllr (by decide +kernel) c1898tlll_closed c1898tllr_closed
theorem c1898tlrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrl.values = true := by
  decide +kernel
theorem c1898tlrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrr.values = true := by
  decide +kernel
theorem c1898tlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1898tlrl c1898tlrr (by decide +kernel) c1898tlrl_closed c1898tlrr_closed
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1898tll c1898tlr (by decide +kernel) c1898tll_closed c1898tlr_closed
theorem c1898trll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trll.values = true := by
  decide +kernel
theorem c1898trlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trlr.values = true := by
  decide +kernel
theorem c1898trl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1898trll c1898trlr (by decide +kernel) c1898trll_closed c1898trlr_closed
theorem c1898trrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrl.values = true := by
  decide +kernel
theorem c1898trrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrr.values = true := by
  decide +kernel
theorem c1898trr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1898trrl c1898trrr (by decide +kernel) c1898trrl_closed c1898trrr_closed
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1898trl c1898trr (by decide +kernel) c1898trl_closed c1898trr_closed
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 838303437
noncomputable def c1899tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x167b2318b04c9e36462c01678d918b04c9ec8c62c00990003794000000006024f580001804c9e0001630167806c8b0
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c9e000d8b400b462c7d40000000ca0400b322c7d4059f18c62c000b0d8c7d40264c8b1f50099462c7d4
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316346861744) c1899tll c1899tlr
noncomputable def c1899trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8b2b640048d8cac9001318b2b24099463163d002c36458f4099323163d002cc8c58f400b463163d
noncomputable def c1899trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca9d20c0004595b260000329d20c004c59591e00000194e080004595382001201964780003195b26
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73583321) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41071068733) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11656318b2311b2318b19160d8c00d801940018000), (unpackWindows 5 3 5 0x160264993c0048000), c1899t⟩
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tll.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlr.values = true := by
  decide +kernel
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316346861744) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trl.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trr.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73583321) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41071068733) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 838335437
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff300fc833ce3c3f430fdcc3f7f0fd303f0f03cfc0f3f030000c0f030cc0f000f1
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 838343437
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1cc0f4c0fc3c0c7f031300f3c03c000c330303c0c3303c
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf30ce3c33833cecc3f403f2303f7c0fd0c3f430ce
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 838351437
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf380ff33c03b30fd00fc833ce3c3c4c0fc003c4f030000c3c030cc0f030fd
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 838375437
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f003fc0c3f330fc3c3f0f03cfc0f3f030000c0f030cc0f0c0fc
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff33c3f7f0fd00fc800f10c3f4f3fc0cff333fcfcff330fd
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
