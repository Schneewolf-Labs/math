import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1886M : Machine 4 := unpackMachine4 709547257
noncomputable def c1886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ccff330ccc033c0cf3330f00fc3c3000c303003c33f0
noncomputable def c1886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd3f07fc100f7cc10f070c1c0040c133073c1
noncomputable def c1886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1886tll c1886tlr
noncomputable def c1886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32303b332f0c83323cc8032c0c83fd33f7cfdcff4c32
noncomputable def c1886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f0cccf3f3cccce3f38f0e0c3b30efc38c33
noncomputable def c1886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1886trl c1886trr
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1886t⟩
theorem c1886tll_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tll.values = true := by
  decide +kernel
theorem c1886tlr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tlr.values = true := by
  decide +kernel
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1886tll c1886tlr (by decide +kernel) c1886tll_closed c1886tlr_closed
theorem c1886trl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886trl.values = true := by
  decide +kernel
theorem c1886trr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886trr.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1886trl c1886trr (by decide +kernel) c1886trl_closed c1886trr_closed
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 712747257
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0380c133f7c0c00c3c30c007cfd
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 715947257
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c0040c100c3c30f0330c1
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc0e
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 719147257
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fdf03300100c0c30f0c00c1
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0ec0cfc333ccbf32f0c8332ccc8c0e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 725547257
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf30cc8c32f0cbc0e33f70010304c0c00c3c30f033cfd
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 728747257
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f03bc33f0cbcfd30c8332f0f40c130f7c0c00c3c30c004cfd
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 731947257
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfdf3f700100c3c30f0300c1
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 741547257
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0f80c133f7c0c00c3c30c007cfd
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 744747257
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f0fbc330cc8c32f0c8c3e33f7c010307c0c00c3c30c007cfd
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 747947257
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0f80c133f7c0c00c3c30c007cfd
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 751147257
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0f80c133f7c0c00c3c30c007cfd
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 757547257
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c1c30703d3333ccc00c3c30f033001
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3ef0cccf3ccc8f3230cbc320ccbf32
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 760747257
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0f80c133f7c0c00c3c30c007cfd
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 4546355257
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c0040c100c3c30f0330c1
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 17346355257
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fc33230cbc32f0cc0c133f7c0c00c3c30c007cfd
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 706371257
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1c0040c13f33ccc0f33fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30cc8c32f0cbc333ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 715987257
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c32f3f4032f0c80c1c307c0c00c3c30c004cfd
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ff38c33f0cc3cecf380cefcc800ec338fce
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 728787257
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e6e9b5000e39c66d4000466e2010000000c8040003a6e2013b56000e6d4076cdd38b801db38ce2e0076800040c00000000601ab6800018001da01ce2e0ed40000201
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xee9b9a4c003c66e6933b560001a4c0038003693000e39b9a4c0004e3371e01da00116880004dc4382000f19c66d400000643820001374dc78076807372e
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000806837) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x138ce6e980738ce2e9c4738c66e74dc39b80018000), (unpackWindows 4 3 5 0x1da76ac0038000), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000806837) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 744787257
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3fffbc330ffbc320cc8ffef3f40c133f7c0c00c3c30c004c32
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 747987257
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cb00100c3c30f0300c1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfffef0cc3fef0f8cfef3f8ffe
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 8386395257
noncomputable def c1906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc33c0c0c30f0cfcc3cf000c3c300cc3ff0
noncomputable def c1906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d0f073c1c0f40c1ff33001cc070c1
noncomputable def c1906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1906tll c1906tlr
noncomputable def c1906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc8ffd33f7cfdcff7ffd
noncomputable def c1906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcc3cf3f3fcf3f0cff3333ccff3
noncomputable def c1906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1906trl c1906trr
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1906t⟩
theorem c1906tll_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tll.values = true := by
  decide +kernel
theorem c1906tlr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tlr.values = true := by
  decide +kernel
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1906tll c1906tlr (by decide +kernel) c1906tll_closed c1906tlr_closed
theorem c1906trl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trl.values = true := by
  decide +kernel
theorem c1906trr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trr.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1906trl c1906trr (by decide +kernel) c1906trl_closed c1906trr_closed
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 9666395257
noncomputable def c1907tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff330013c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c1907tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f733d3cf7f3dcf0703dcc040c1c30433d
noncomputable def c1907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1907tll c1907tlr
noncomputable def c1907trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccf333ccbf3230ccc32f0cbffdcff4ffd00c8332
noncomputable def c1907trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3fcfff303cccf3f3cc0cf
noncomputable def c1907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1907trl c1907trr
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1907t⟩
theorem c1907tll_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tll.values = true := by
  decide +kernel
theorem c1907tlr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tlr.values = true := by
  decide +kernel
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1907tll c1907tlr (by decide +kernel) c1907tll_closed c1907tlr_closed
theorem c1907trl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907trl.values = true := by
  decide +kernel
theorem c1907trr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907trr.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1907trl c1907trr (by decide +kernel) c1907trl_closed c1907trr_closed
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 21186395257
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdc0f40fd0307fccc0043c10f30cccf3303f000c3c30f030fcc
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3fcfcf30fcfff3f0cfc320ccb3fdf3f43fd30c8cf3
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 22466395257
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdc0f40c10f070fdff33ccc3f33c0c00c3c303333001
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffffffcc3f33fcc3ff33cc332f0ccc323ff7ffdf0cbcf3
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 706251277
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0c00c3c30c0300c1
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf32c0c8332cccbf32
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 706259277
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc30700d333400100c3c30f0300c1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf32c0c8332cccbf32
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 709467277
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32c03b0323337ccd0304030f0c3c0cc304332
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 712667277
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c304ccdf33400100c3c30f0300c1
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cff320ccb3323ccb00e
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 715867277
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340c100c3c30f0330c1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cff320ccb3323ccb00e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 719067277
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc03330cccf3fcc800e0ccb3323ccb00e
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 725467277
noncomputable def c1916tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30330c0f030fc0c00c30f00c03030000c30030300c33030
noncomputable def c1916tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc030f3303c3c0f00cff0c033300f0c33c303f0c33330
noncomputable def c1916tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248880) c1916tlll c1916tllr
noncomputable def c1916tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30307fc0c0030700c10f0333c0cc3030cc0cf3030fc0c
noncomputable def c1916tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334c0cdf033430cdfc30400cd0c30730c13c30700cd
noncomputable def c1916tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c1916tlrl c1916tlrr
noncomputable def c1916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c1916tll c1916tlr
noncomputable def c1916trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cb3ccd0cf3733cd33337cccdfc3340ccdc33343ccd
noncomputable def c1916trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0038f332fccc8000ef0cc8333200ccb033230ccb3332
noncomputable def c1916trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c1916trll c1916trlr
noncomputable def c1916trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b030e30c3bc30e3303bcc0ef00380c0ec3038030e
noncomputable def c1916trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc30f3cc3ccf0f3cc0cf3c333cc3bf30e3033b3333
noncomputable def c1916trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1916trrl c1916trrr
noncomputable def c1916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1916trl c1916trr
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1916t⟩
theorem c1916tlll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlll.values = true := by
  decide +kernel
theorem c1916tllr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tllr.values = true := by
  decide +kernel
theorem c1916tll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248880) c1916tlll c1916tllr (by decide +kernel) c1916tlll_closed c1916tllr_closed
theorem c1916tlrl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlrl.values = true := by
  decide +kernel
theorem c1916tlrr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlrr.values = true := by
  decide +kernel
theorem c1916tlr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c1916tlrl c1916tlrr (by decide +kernel) c1916tlrl_closed c1916tlrr_closed
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c1916tll c1916tlr (by decide +kernel) c1916tll_closed c1916tlr_closed
theorem c1916trll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trll.values = true := by
  decide +kernel
theorem c1916trlr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trlr.values = true := by
  decide +kernel
theorem c1916trl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c1916trll c1916trlr (by decide +kernel) c1916trll_closed c1916trlr_closed
theorem c1916trrl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trrl.values = true := by
  decide +kernel
theorem c1916trrr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trrr.values = true := by
  decide +kernel
theorem c1916trr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1916trrl c1916trrr (by decide +kernel) c1916trrl_closed c1916trrr_closed
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1916trl c1916trr (by decide +kernel) c1916trl_closed c1916trr_closed
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 728667277
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdc0370c10034c0df0070013007c0c00c3c3000040c1
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f03b00e3038c33fccb3323ccbc32c0c8c320cc800e
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 731867277
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80c100c3c30f0330c1
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccb00e
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 735067277
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ccdf3340c100c3c30f0330c1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf00eccc8f32fcc8c33
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 741467277
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0f8c3333cff320ccb3323cc803e
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 744667277
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304ccdf334c0100c3c30f0300c1
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cc03eccc8f32fccb03e
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 747867277
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80c100c3c30f0330c1
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf03eccc8f32fcc8c33
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 751067277
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32c0fb0323337ccd0304030f0c3c0cc304332
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 757467277
noncomputable def c1924tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79edad5540001586df60079d61b7a801e7586d4f007981ad5540001587ec7007981bb7a800000000601474800018001e60001430079edbb7a8
noncomputable def c1924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a38003e2501e6d6d60a400035b52013cd406d70740006db5c1d000f0db6bc000000032010001b6b6b826a3800daf0000eddb6bc0000436f201
noncomputable def c1924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045020990176) c1924tll c1924tlr
noncomputable def c1924trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7e01bb6be01f9b6edaf8f35000ddb63cd4ddb76d8f35436ddb60001b790e0800036a4382000f0dbf934f35000038200000190e0947e000068e
noncomputable def c1924trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed6d664e6a38000483000e000e64c003c36f99300310db5b58f3536b0dee000edac3f3a6ac000d6d60030ddb5b5800b36b0dfe
noncomputable def c1924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33913157310) c1924trl c1924trr
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997654093) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x561bdb7606edadab6b086df0db5bb6edad035a00340018000), (unpackWindows 5 3 5 0xf33cd5351c0038000), c1924t⟩
theorem c1924tll_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tll.values = true := by
  decide +kernel
theorem c1924tlr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tlr.values = true := by
  decide +kernel
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045020990176) c1924tll c1924tlr (by decide +kernel) c1924tll_closed c1924tlr_closed
theorem c1924trl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924trl.values = true := by
  decide +kernel
theorem c1924trr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924trr.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33913157310) c1924trl c1924trr (by decide +kernel) c1924trl_closed c1924trr_closed
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997654093) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 767067277
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32c0fb0323337ccd0304030f0c3c0cc304332
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 1986275277
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3cff32ccc8f3230cf0323337ccd0304030f0c3c0cc304332
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 3266275277
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c304ccdf33400100c3c30f0300c1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3cff320ccb3323cc8c33
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 4546275277
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340c100c3c30f0330c1
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3cff320ccb3323cc8c33
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 5826275277
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf3f3cc00ffcc80330ccb3323cc8c33
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 10946275277
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80c100c3c30f0330c1
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 12226275277
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ccdf3340c100c3c30f0330c1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3ccc33ccc8f32fccbc33
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 14786275277
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fff320ccb3323cc8c33
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 17346275277
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80c100c3c30f0330c1
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3ccc33ccc8f32fccbc33
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 18626275277
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccf3f3cff32ccc8f3230cf0323337ccd0304030f0c3c0cc304332
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 25026275277
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccf3f3cff32ccc8f3230cf0323337ccd0304030f0c3c0cc304332
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 3266291277
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0c1c0040c1333730c3c33c0c00c3c300c33f0c
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc0f30cfc3333cff3203cb332f0c83323ccb0f2
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 4546291277
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f0c03070c10c3330c00c3c30f030f0c
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3333cfcf3fcc80f20ccb3323ccb0f2
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 8386291277
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304ccd3c33f0c0307c0c0c3000c00c3c30c03330c
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc0fc3c8c3333ccf32fcc833200cb032ccc80f2
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 12226291277
noncomputable def c1939tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xecff353000071fcb1c0000cff2c70079b3fc7a801e60001430079b3fc50c0000000060147480001800000cff0600f35007cb1c
noncomputable def c1939tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf38f18cfe03ce2c633f80008f18cfe001e3c633f80008b18cfe000220633f80078818cfe03ce20633f80078b18cfe0
noncomputable def c1939tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656571543520) c1939tlll c1939tllr
noncomputable def c1939tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ff8fe4d000ec67f914079b19fe450001c67f914f35019fe450000000c8040007f832019a8e000f894000319fe45
noncomputable def c1939tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb319faf2002c067ebc807d019faf23cd4c67ebc800b7f8faf200000190e0800070643829aac000ebc8f35019faf2
noncomputable def c1939tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019231106) c1939tlrl c1939tlrr
noncomputable def c1939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415448032) c1939tll c1939tlr
noncomputable def c1939trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ab3fc63f000e000e64c003ff8399301e6c6622ae6a380004833cd5c67ebc800b719faf201f5c67ebc956a800060f
noncomputable def c1939trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d718cc5701f4c63315cf35718cc57002dc63315cf35318cc573cd4063315c00b018cc5701f4063315c00b318cc57
noncomputable def c1939trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657242631255) c1939trll c1939trlr
noncomputable def c1939trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16a818c67f05aa00319fcfaa800c67f9aaa06319fc003b1988eb3cd4066236c00031988db0001c66236e6aa800c67f
noncomputable def c1939trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfaaff8c67f3eabc6319fe6aaff8c67f05abfe319fe6aaf18c67f9aaac6319fc16ab18c67f3eaac6319fc16af18c67f
noncomputable def c1939trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1076562019967) c1939trrl c1939trrr
noncomputable def c1939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086535767) c1939trl c1939trr
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33606466290) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x719f633e067d9fe7f8fff19c6318c6018c0019fe0c0018000), (unpackWindows 8 3 5 0x1f5355800b00f33cd5351c0038000), c1939t⟩
theorem c1939tlll_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tlll.values = true := by
  decide +kernel
theorem c1939tllr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tllr.values = true := by
  decide +kernel
theorem c1939tll_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656571543520) c1939tlll c1939tllr (by decide +kernel) c1939tlll_closed c1939tllr_closed
theorem c1939tlrl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tlrl.values = true := by
  decide +kernel
theorem c1939tlrr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tlrr.values = true := by
  decide +kernel
theorem c1939tlr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019231106) c1939tlrl c1939tlrr (by decide +kernel) c1939tlrl_closed c1939tlrr_closed
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415448032) c1939tll c1939tlr (by decide +kernel) c1939tll_closed c1939tlr_closed
theorem c1939trll_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trll.values = true := by
  decide +kernel
theorem c1939trlr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trlr.values = true := by
  decide +kernel
theorem c1939trl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657242631255) c1939trll c1939trlr (by decide +kernel) c1939trll_closed c1939trlr_closed
theorem c1939trrl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trrl.values = true := by
  decide +kernel
theorem c1939trrr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trrr.values = true := by
  decide +kernel
theorem c1939trr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1076562019967) c1939trrl c1939trrr (by decide +kernel) c1939trrl_closed c1939trrr_closed
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086535767) c1939trl c1939trr (by decide +kernel) c1939trl_closed c1939trr_closed
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33606466290) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 14786291277
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f0c03070c10c3330c00c3c30f030f0c
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3333cfcf3fcc80f20ccb3323ccb0f2
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 17346291277
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203070c1333730c3c33c0c00c3c300c33f0c
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf330fcc33f0cccf3fcc80f20ccb3323ccb0f2
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 18626291277
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f0c03070c10c3330c00c3c30f030f0c
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf330fcc33f0cccf3fcc80f20ccb3323ccb0f2
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 712699277
noncomputable def c1943tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e389e2740f7880789d001e349e2740f78d2789d001e23c52740078cf149d000000000601474800018001e2000143007880789d0
noncomputable def c1943tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x788f14629000149e28740006278a1d8a8e000f0940004f14a1d0000000c804000629420100013c50804f150078a1d
noncomputable def c1943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063241877968) c1943tll c1943tlr
noncomputable def c1943trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14a10e08003e278a5d3c540000e08000006438201ee3c4f114003cf13c4501f53c51cc4003e293c45000e3c4f11407bcf13c45
noncomputable def c1943trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7bcf148bb000e3c5224c003cf1489301ee3c522ec0038003893000f8a33518003e28ebea8a8e000120c003e294893
noncomputable def c1943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103302018) c1943trl c1943trr
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33570244401) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x189e293c00789e283c5314a4f131e278a4c0018000), (unpackWindows 6 3 5 0x7b80f13c55151c0038000), c1943t⟩
theorem c1943tll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tll.values = true := by
  decide +kernel
theorem c1943tlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlr.values = true := by
  decide +kernel
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063241877968) c1943tll c1943tlr (by decide +kernel) c1943tll_closed c1943tlr_closed
theorem c1943trl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trl.values = true := by
  decide +kernel
theorem c1943trr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trr.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103302018) c1943trl c1943trr (by decide +kernel) c1943trl_closed c1943trr_closed
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33570244401) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 715899277
noncomputable def c1944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc3ebc9ce7c30face739f0f3eb39ce7c30fa8e739f0c3ea01ce7c3cfa80739f0f3ea39ce7c30fa80039f001e339f2760078f27c9d801e201f2760000000018051d20000600078800050c01e239f2763cfa80039f0
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf3e4f91407f4e7cb3d000e3e4f91407f0e7cb3d01e23e598a400c0e7cb3d003139f2cf4000727cb1d00013e58804f15007cb1df3eb3e4e7c30fa8f939f0f3ea3e4e7c30facf939f00000000c8062a38003e25
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4190531697136) c1944tll c1944tlr
noncomputable def c1944trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fd3e59ec800072dac1e01fc3e59ec800072c43823c540000e0800000643820001cb68e080004f96d61061fc9cf954fe7f273e55061f39cf954fe78073e55061e39cf954fe78e73e553f9f39cf954003cf96d79
noncomputable def c1944trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf3e5a3acfe7f27cadb000e3e5a3acfe7ce7cadb3f9e39f2b6c187ce7cadb061fc9f2b6cfe7807cadb000f3e5a24c187807cadb000e000e24c00c0f967ea00313e59faa2a38000483000e3e5a24c1878e7cadb
noncomputable def c1944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059901254) c1944trl c1944trr
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105092955733) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x393e4e7c1cf801f27cb0f969f263e4f939ce731ce601cc0018000), (unpackWindows 9 3 5 0xfe003003c4fe7830f3c55151c0038000), c1944t⟩
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  decide +kernel
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4190531697136) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944trl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trl.values = true := by
  decide +kernel
theorem c1944trr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trr.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059901254) c1944trl c1944trr (by decide +kernel) c1944trl_closed c1944trr_closed
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105092955733) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 719099277
noncomputable def c1945tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x51f18c6380077e2318e001df88e2320fa7e2388c801df18c6380fa780788c801df18e2320077800050c00000000601474800018001de01e2320fa7c6388c8
noncomputable def c1945tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de3c498a4003c631c3d000118e2474000623891d7a8e000f094000000320100011c48804077c7118e001de3c463801478f118e0051f1c46380ef5007891d
noncomputable def c1945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88015575264) c1945tll c1945tlr
noncomputable def c1945trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x18910e080004716382000f88e2da4ef5000038200000190e08003c711c3d01f51c470f40038f11c3d000f88c70f400a6231c3d01f43c470f40004638b51
noncomputable def c1945trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e2387db002988e1f6c07d47127b3000f18e1f6c00a46387db000e3c49e4c003c712793000f89334f9ea38000483000e000de4c07d0f127b3
noncomputable def c1945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74541598) c1945trl c1945trr
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2757958717) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x188e231c00788e243c4a3888f11c46318c40018000), (unpackWindows 7 3 5 0x3e800a00ef3bd4f51c0038000), c1945t⟩
theorem c1945tll_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tll.values = true := by
  decide +kernel
theorem c1945tlr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tlr.values = true := by
  decide +kernel
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88015575264) c1945tll c1945tlr (by decide +kernel) c1945tll_closed c1945tlr_closed
theorem c1945trl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trl.values = true := by
  decide +kernel
theorem c1945trr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trr.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74541598) c1945trl c1945trr (by decide +kernel) c1945trl_closed c1945trr_closed
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2757958717) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 725499277
noncomputable def c1946tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95df88e234257780788d001df88e2340000519a91c00000000601474800018001de000143007780788d0
noncomputable def c1946tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf1c470f40038f11c3d04ae3c470f5ea38003c2500011c50804ef50078a1d000188e28740778f14629
noncomputable def c1946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1946tll c1946tlr
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4af1c51ecc12b8f147b3000f1c51ecc003c714793000e000de4c0038f14793000e3c51ecc009628cbea00018a30e08003e28cd3e00000190e080004714649002588e2974ef5000038200018a10e09ea38000483
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80470940733) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x623800f11c5078a47111e238a300018000), (unpackWindows 7 3 5 0x95c00900ef3bd4f51c0038000), c1946t⟩
theorem c1946tll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tll.values = true := by
  decide +kernel
theorem c1946tlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlr.values = true := by
  decide +kernel
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1946tll c1946tlr (by decide +kernel) c1946tll_closed c1946tlr_closed
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80470940733) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 728699277
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x168d2474000499691d3bd401d247400046922010000cb48804000523491d01df265a320077d2348c801df68d2320077800050c00000000601474800018001de01d23200000003201
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf1a49e4c003b2d2793000e000de4c003d24cb3e7a8e000120c0038e9279300014910e08ef5000038200000190e08003c691a3d01de3a498a40038e91a3d000ecb468f40005a44382
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2105473514021) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4996b46948d003a32d28d243a49968c6911d2349300018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2105473514021) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 731899277
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x778f526290000cbea475ea38003d253bd401ea474000475220100017d488040006a3a91d01f3a932fc0077ea3a8c801decbea320077800050c00000000601474800018001de01ea3200000003201
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3c99ccd3000f1d49e4c003df52793000e000de4c003ea4ce3e7a8e000120c0038f527930000ce50e0800000643820001a910e08003c997d65000f1d474f4003df51d3d3bd40000e08000499ca1e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955587901) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x24ce32fad47401ea4cbdf528ea43d4afa8c7511ea3a9300018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955587901) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 741499277
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x189e2874f150078a1d000169e28740004f142010000000c8040003ed4201000147da874078da789d001e347da74007880789d001f63c51ec0000000018051d20000600078800050c01f73c51ec0078e2789d0
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3cf14893000efb5224c0038f148938a8e000120c0006284382000f8a33718003800389300000190e08003e28fb6d3c540000e080038f13c4501e23c518a4003bed3c45000f3c4f1140005a84382
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380351421477) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6278b4f001e28fb4f141e28fb527898f137da78a3c0018000), (unpackWindows 5 3 5 0xf13c55151c0038000), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380351421477) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 744699277
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe000e24c003da4eae68a8e000120c003da4ccc63c540000e080000064382000f693ab5807c8ed27318a8e000ec940788ed26290000000c804000000018051d20000600078800050c3c5401da47407a8ed2739
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b480018000), (unpackWindows 5 3 5 0xf13c55151c0038000), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 747899277
noncomputable def c1951tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3afa8e739e8ebeb39ce7a3afa80039e801e389ea760078ea7a9d8ebea01ce7a0078807a9d801e239ea760078800050c00000000601474800018001e3ab62760078ce7a9d8
noncomputable def c1951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22a38003d2501e23d598a4000627ab1d0001ab62c74f15007ab1d0001a9eac74000000320100016c58807afa8f539e8ebeba9ce7a3afadb139e8ebeb3d4e7a00004f56201
noncomputable def c1951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4053075966440) c1951tll c1951tlr
noncomputable def c1951trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6438200018b10e08003cf56c753f5f89cf554fd7ea73d553c540000e08fd78073d553f5e39cf5540038f53d4501fb39eacf4003db13d45000f3d4f514fd7ce73d55
noncomputable def c1951trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfd7e27aadb3f5fa9eab6cfd78e7aadb000f3d5a24cfd7807aadb3f5f39eab6c0038003893000f6c5a24c003eaccec601fa3d59ec807ecf567b28a8e000120c0038f56893
noncomputable def c1951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111952770) c1951trl c1951trr
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33972267837) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1a9eb13d4e7a1cf401eb56c4f561ead6c5a7a98f53b627a9cf139ce731ce601cc0018000), (unpackWindows 7 3 5 0x3f40789faf3c55151c0038000), c1951t⟩
theorem c1951tll_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tll.values = true := by
  decide +kernel
theorem c1951tlr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tlr.values = true := by
  decide +kernel
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4053075966440) c1951tll c1951tlr (by decide +kernel) c1951tll_closed c1951tlr_closed
theorem c1951trl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951trl.values = true := by
  decide +kernel
theorem c1951trr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951trr.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111952770) c1951trl c1951trr (by decide +kernel) c1951trl_closed c1951trr_closed
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33972267837) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 751099277
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77da368c83e5e01da320077d2368c83e5f48da320077c6d48c800000000601474800018001de000143007780768c8
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a8e000ec94000523691d000168da47400046d491d0000000c8040005a9220100011b48804ef5007691d
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071554717896) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5244382000f68da994ef5000038200000190e08003c6d1b3d000f6a46cf40038ed1b3d01f23b46cf407cc6d1b3d
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f31b49ecc003c6d279301f23b49ecc003da92793000f69332f9ea38000483000e000de4c0038ed2793
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94651266) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093578793) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46d48d803b46d48da43b4ad4946d11da36a440018000), (unpackWindows 6 3 5 0x7c80ef3bd4f51c0038000), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071554717896) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94651266) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093578793) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 757499277
noncomputable def c1953tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78e5ba9d801e367654d000059d96d001e201ea76000059dda1c00000000601474800018001e20001430078d9d96a8
noncomputable def c1953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a8e000f49400065bab1d0001a9eac740004f562010000000c8040003b2d2010000dd58804f15007ab1d
noncomputable def c1953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32458123736) c1953tll c1953tlr
noncomputable def c1953trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ab10e08000006438200019690e08003cf53d45000eecb75140038f53d45000edd4f514f150000382
noncomputable def c1953trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf3d5a24c0038f56893000edd5a24c00380038933c55ab3b39800a6acecf68a8e000120c003bb2d893
noncomputable def c1953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1051520710) c1953trl c1953trr
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32362555177) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x353d65ba00f567667ab37561ead3d4dba98f53d59cecb40018000), (unpackWindows 5 3 5 0xf13c55151c0038000), c1953t⟩
theorem c1953tll_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tll.values = true := by
  decide +kernel
theorem c1953tlr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tlr.values = true := by
  decide +kernel
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32458123736) c1953tll c1953tlr (by decide +kernel) c1953tll_closed c1953tlr_closed
theorem c1953trl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953trl.values = true := by
  decide +kernel
theorem c1953trr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953trr.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1051520710) c1953trl c1953trr (by decide +kernel) c1953trl_closed c1953trr_closed
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32362555177) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 760699277
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x178d2474000499791d3bd401d247400046922010000cbc8804000523491d01df265e320077d2348c801df78d2320077800050c00000000601474800018001de01d23200000003201
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf1a49e4c003b2f2793000e000de4c003d24cbbe7a8e000120c0038e9279300014910e08ef5000038200000190e08003c691a3d01de3a498a40038e91a3d000ecbc68f40005e44382
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2105473514021) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4997bc6948d003a32f28d243a49978c6911d2349300018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2105473514021) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
