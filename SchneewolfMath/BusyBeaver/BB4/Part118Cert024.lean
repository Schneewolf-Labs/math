import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c2065M : Machine 4 := unpackMachine4 15017497217
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8968003c4d0000f7e2cd400061f8b3500083c5a8940003f1620100018b514440448078b35011200008040d9e1ef7e003663c3df800d980787d8000000006012d980001800366f7bdf800000003201
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1af7e271c006e1f89c700018b45aac0003f11693225a000267c0068f169c7000987e23680050f168d20008f7e23688920000382001b87bf1340068f0fc4d000800012380448007693
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1809775693) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x61f87bf001e078b0f0fc3def7bc0018000), (unpackWindows 5 3 5 0x112d001a02240020000), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1809775693) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 15017505217
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc133340c100c3c3030070c1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcf8cf3f3cf33e00fb03e0cf8f3e
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 15017577217
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f40fd33f40c100c3c3030043c1
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff8cf3f3cc03e3ff7ffdc0c80fe
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 15017585217
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3ffff83fe3ff8cf3c0c8cfdf3f4c0100c3c30030403e
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 21417441337
noncomputable def c2069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff303ccc0cf300f0c000c00c3000c3030cc
noncomputable def c2069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8cc3230cc800c10f00433010fc04c032
noncomputable def c2069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c2069tll c2069tlr
noncomputable def c2069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc30f30f3cc003e333c8c3f233fc80c3e
noncomputable def c2069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff3cffcff3f3c0fcfc3f3ccfcf0ff
noncomputable def c2069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2069trl c2069trr
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2069t⟩
theorem c2069tll_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tll.values = true := by
  decide +kernel
theorem c2069tlr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tlr.values = true := by
  decide +kernel
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c2069tll c2069tlr (by decide +kernel) c2069tll_closed c2069tlr_closed
theorem c2069trl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069trl.values = true := by
  decide +kernel
theorem c2069trr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069trr.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2069trl c2069trr (by decide +kernel) c2069trl_closed c2069trr_closed
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 21417441377
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fc33e00fb03eccfb0c13304c0100c0ccc0307032
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 1065441237
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3030703200f83cc00c000c0330c01
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 1065505257
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd0033700cdcf30730c10f3040fc1003043001cc00403cc000c003f030f3030c1
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3033cc3cf30c3ccc33e00ffb30f3300f8c332000f8c032c33343ccd00cc8033e
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 1065545257
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3e33cf03203f70fd00f80c13007c013f300300f333ccff330c1
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 1065585257
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f04c3d03f4c0100c03f00f300c1
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 1065505277
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e03f80c100c03cc3004c0d
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 1065553277
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3c0fb03200f80fec304c0103043cc00c0ccccf30c3d
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 1065585277
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e03f80c100c03cc3004c3d
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 4905441297
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e33cc0c100c03cc3007032
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 8745441297
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100f30c3cc000c0033030cc03001
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033c30f3cc3cc00cf300f8033ecf304c032000f8c33e
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 17705441297
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffcf303fcc3ec0c803e33cc0c13007c013f300300f333ccff330c1
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 18985441297
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cf30c010304ccc00c00ccc3303cc
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30fccf300f8c33f0cc03f
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 1065585337
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe0c3cc003ecc0f4c03203cf800c10330403cc000c00f300c00433c1
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 1065505357
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f01cfc043001cc0040f0130f300fcc000c00ff000f30cfcc
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd0cf373fc1cc03430cdccf040fc10c30730c10cf043fc1
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33e30cf8cff2000f8c03e00fc8c3f20ff373fcd300c80ff2
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc30f3cc3cc0ff330ff80ffe33cf8c0fe00ff8cffe
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 1065585357
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c130f4c0100c03f00f30301
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03ec0c80f20fc80fe
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 1065457377
noncomputable def c2085tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x35e600000100583a10074d5600043400001004a7980000040170a7801d35580435e0074d5600000000000c000000691243000001001d368d1635e0074d560
noncomputable def c2085tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3563400077934435e1d36984539c2800077934a58d0001de4d58d780000607583a10000181d000000003100400004490c40170a7800006074010d4da45e25
noncomputable def c2085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 255464654767105) c2085tll c2085tlr
noncomputable def c2085trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x10000034384344000007027981000001c0a1604000007022963474d559e4d58d1d35567935e6001d339a4e70a1d3556790043474d559e5e60e1d355c85
noncomputable def c2085trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3a16000074c4c010d0001d31329e6000074c4cd7980001d31310d5801d3355963560074cd560000074da4449e60e0001e14e70a5801d3355800004da44903
noncomputable def c2085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18942676238) c2085trl c2085trr
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426181022501461) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1d36801d34da45a4490001c0000), (unpackWindows 18 3 6 0x60e85635e10d79c29e60e70e85835e60a79858d58435670a59e60e35634a58d00434e70a000100000), c2085t⟩
theorem c2085tll_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tll.values = true := by
  decide +kernel
theorem c2085tlr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tlr.values = true := by
  decide +kernel
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 255464654767105) c2085tll c2085tlr (by decide +kernel) c2085tll_closed c2085tlr_closed
theorem c2085trl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085trl.values = true := by
  decide +kernel
theorem c2085trr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085trr.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18942676238) c2085trl c2085trr (by decide +kernel) c2085trl_closed c2085trr_closed
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426181022501461) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 1065489377
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330103f3030010f0040f0c000c003f000c3003cc
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c83fcd300c83ccd003040fc10c33433cd
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c2086tll c2086tlr
noncomputable def c2086trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8c3f233fc8c0f230cc80f3233cc8ccf2
noncomputable def c2086trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc3cf30cfcc30f300ff80ffe003cc0cf3
noncomputable def c2086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c2086trl c2086trr
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086trl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trl.values = true := by
  decide +kernel
theorem c2086trr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trr.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c2086trl c2086trr (by decide +kernel) c2086trl_closed c2086trr_closed
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 1065497377
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3400c103f043001000c003f000f300c01
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc03fe0c3cc0f320f334c03200cc8003e
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 1065537377
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22f678daaf6acc80f1649cb3a0002a740003d23201ab3a0002a74045c6cfda5676a00008072ce80f19540116000080400200f1b2c0000000060000059e9180ab3a03c65500000003201
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x458007893676a001e24d9961e32cf66658001fb1b7561e32cf600011b3d20c00259e958e000078d9e4bb5200003825eea03c59648b200003820008000163b7560007ec6
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490869876297) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1b00f18d9f67a40038000), (unpackWindows 12 3 5 0xcb3b56748bde599ab32ced57bab32cdd58022c0020000), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490869876297) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 1065569377
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf3000f8c03203cc803fe0c3f400c103f0403cc000c003f00c0043cfd
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 1065577377
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf300ff830f303cc803fd300c8003e0c3f400c103f0403cc000c003f00c0043cfd
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 1065585377
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf3000f8c03203cc803fe0c3f400c103f0403cc000c003f00c0043cfd
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 1065449397
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc0cf0
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30343c1cf04fc103070c1cf30c013c04cc1
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cfb0f2cfc803e3f3703233343cdcf37332
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3333ccccf3cff8c3303fb0fe0ff8333
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 1065457397
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x301c004c01cf330cc0f300013fc03f0cfc30f000c00f033c00cc
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c340cd0c3700d303730d3f043c1cf070c13c040c1330400d
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c2093tll c2093tlr
noncomputable def c2093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e0fc80f2c3cb3f20cc8032c0cb3cd33343cd3f37332
noncomputable def c2093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f3cccf3fe0ccf0feccf80fe0ff8f33
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093trl.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093trr.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 1065465397
noncomputable def c2094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c3303cccf30cf000c00f0c3c00cc
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3f04c0d3c343c103070c133073c1
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2094tll c2094tlr
noncomputable def c2094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecfc803ec0fb332cf34fcdc0cb0f2
noncomputable def c2094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2094t⟩
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tll.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlr.values = true := by
  decide +kernel
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trl.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trr.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 1065489397
noncomputable def c2095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc300cc003300c0c300f0c3c333000c03303cc0cf0
noncomputable def c2095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0d0f073c13f040c1c304c010f333cc3c04cc1
noncomputable def c2095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2095tll c2095tlr
noncomputable def c2095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f833ec3cb3f200f8fcdc0c83cdc334ccdcf37332
noncomputable def c2095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ccf3333ccc033c0cc3fe03fb0fecff8c33
noncomputable def c2095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2095trl c2095trr
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2095t⟩
theorem c2095tll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tll.values = true := by
  decide +kernel
theorem c2095tlr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tlr.values = true := by
  decide +kernel
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2095tll c2095tlr (by decide +kernel) c2095tll_closed c2095tlr_closed
theorem c2095trl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trl.values = true := by
  decide +kernel
theorem c2095trr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trr.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2095trl c2095trr (by decide +kernel) c2095trl_closed c2095trr_closed
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 1065497397
noncomputable def c2096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cf330cc0f300013fc03f0cfc30f000c00f033c00cc
noncomputable def c2096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0d303400dc03430dcf04cc10f040c1cc04f01c304fc1
noncomputable def c2096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2096tll c2096tlr
noncomputable def c2096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecfcb0f20fc803ecccb0320cc8fcd0f373cd00c80f2
noncomputable def c2096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcc333cccc3fe03fb0fecff8f33
noncomputable def c2096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2096trl c2096trr
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2096t⟩
theorem c2096tll_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tll.values = true := by
  decide +kernel
theorem c2096tlr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tlr.values = true := by
  decide +kernel
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2096tll c2096tlr (by decide +kernel) c2096tll_closed c2096tlr_closed
theorem c2096trl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trl.values = true := by
  decide +kernel
theorem c2096trr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trr.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2096trl c2096trr (by decide +kernel) c2096trl_closed c2096trr_closed
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 1065505397
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3400c100f04300d03f303001000c00cf000f303f01
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3033f80f330c3cc0c3e30fc8cff2000f800fe
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 1065569397
noncomputable def c2098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c2098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c2098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2098tll c2098tlr
noncomputable def c2098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03ec0cb3320ff73fd3ff70f2
noncomputable def c2098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2098trl c2098trr
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2098t⟩
theorem c2098tll_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tll.values = true := by
  decide +kernel
theorem c2098tlr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tlr.values = true := by
  decide +kernel
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2098tll c2098tlr (by decide +kernel) c2098tll_closed c2098tlr_closed
theorem c2098trl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trl.values = true := by
  decide +kernel
theorem c2098trr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trr.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2098trl c2098trr (by decide +kernel) c2098trl_closed c2098trr_closed
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 1065577397
noncomputable def c2099tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c043cccf30c0133c00cc00c00f0c3c30cc
noncomputable def c2099tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f4f3d03f73c1c304cc10f04fc1
noncomputable def c2099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2099tll c2099tlr
noncomputable def c2099trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03ec0cb3320ff73fd3ff70f2
noncomputable def c2099trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2099trl c2099trr
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2099t⟩
theorem c2099tll_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tll.values = true := by
  decide +kernel
theorem c2099tlr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tlr.values = true := by
  decide +kernel
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2099tll c2099tlr (by decide +kernel) c2099tll_closed c2099tlr_closed
theorem c2099trl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099trl.values = true := by
  decide +kernel
theorem c2099trr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099trr.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2099trl c2099trr (by decide +kernel) c2099trl_closed c2099trr_closed
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 1065585397
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc30f3003f8c032000f80cfe0c0f400c100f0403cc000c00cf00c0043f3d
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 1065505437
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c13ff3ffc3007cfc0ff3c3c00c3c3033f33fc
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ccf8f3efcf803ec0fbccdf304ccdc0c833e
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 1065545437
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3e33cf0320304cfdf3f403e
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 1065585437
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc03e33f7cfdc0c83fe
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 1065505457
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8cf3c0fb03200f833e33040c1c3073fc00c03fc3004ccd
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 1065545457
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf300fbcfdc0cbc3e0304c01f004ffc00c03fcfff0cfd
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 1065585457
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c03fc3004cfd
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 1065449477
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fff0c0103073fc00c30300ff0ffc
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf333fbcfe33cc03ef307c0dc0cb03e
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 1065505477
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfcfe33cfc3e00f8c3e33fbc0df0040c1fff00300ff0ffc3007032
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 1065553477
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fff0c01f0043fc00c0cfcf3f0ffc
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cccfec0c803ef0fbcfe
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 1065585477
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e33f80c100c03fc3007c3d
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 2345441497
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff33fc30040fc00c3030c0f30fc
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3303f03e330703200f8c33
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 4905441497
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333f03200fb03e30040c100c03fccff30c1
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 8745441497
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0c803e33ccc0100c033c0ff00c1
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 11305441497
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccccf0cf803ec0fb33e33040c1c3073fc00c03fc3007032
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 17705441497
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33cc03ef0fbcf30304c01f004ffc00c03fcfff3032
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 18985441497
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fccf300fbc33f3cc0c1fff0c010ff003033f3cfc3ff3032
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 21545441497
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03e33cc0c100c03fc3007032
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 1065585537
noncomputable def c2118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ffdc0c80fe30f40c10f043fc00c03f03004cfd
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2118t⟩
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  decide +kernel
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 1065505557
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c130040c100c03fccff30c1
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cc0fec3f83fec0f833e3f3703200fb33e
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 1065545557
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff43ffd3c3f40fc10c3f7f0fdfc007f3fc0c00433fc000c003fc3cff000c1
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cff3fe0cff8f3fe0c3ccf03efc0fbc032ffff4c032000f803fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1065585557
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe33cc03e3ff703203f83c130f4c0100c03fc0304cfd
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 1065457577
noncomputable def c2122tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5eac0000806ccd00f19d8011600008048bd00f19d80000000060000065e9180000803c72b28bd00f19d8
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6516001f5148bd1e39b3d5d16001f516ccd0000b1d0000000c8040003d23201a2f40002c74045c72fd25
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1763889381889) c2122tll c2122tlr
noncomputable def c2122trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x800016388b20000382d5880000e099459e33a695eac03c59940459e33a695d1678ce9a75661e33a69
noncomputable def c2122trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66ac001e24c04580078935eac001e24ecca00f15ce000078e5e488ba00f15cea2e803c5738000472f483
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 643732878) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3669512715589) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1c80f18e5f97a40038000), (unpackWindows 14 3 5 0x2ccd517a22f4cd597ab5994a2e845d3566328b5d16022c0020000), c2122t⟩
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tll.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlr.values = true := by
  decide +kernel
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1763889381889) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trl.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trr.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 643732878) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3669512715589) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 1065489577
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33400c103f0430cd03cf003fc000c00ff000cf03001
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0ffe0c3cc03f303fc8003e0ff34c032033c803fe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 1065497577
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3343ccd03f04030d03c343001030040ff0000c003f000ff000c1
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf303fcc03fe03ff830f303cc80ff20ff34c03200cc8003e
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 1065529577
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0f04c010304c3d3ff3cfc0ff03f000c3c30f0f3ffc
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fff83fe3ff8cf333f803e03fb0323ff7ffd0fcbcfe
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 1065537577
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd03043c130f7ffc30043fc00c03f03ff3c01
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f33ffbffe33cc03e03fb0323ff7ffd0fc83fe
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 1065569577
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f043fc00c03f003f0c01
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 1065577577
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f04c3d03f4c0100c03f00ff00c1
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 1065585577
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe33cc03ec0c83f203f8cfd0f04c3d30040300fc03fc0304ffd
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 1065449597
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf04cc10f040c1cff0c01c3070fcc0f00fccfc0030c0c03f03fc03fc
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe33cf03ec0c803ecf34c0d33343cd3f340fe
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 1065457597
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01cff0001c004ff000c03f0cfc03fc
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700d3034fc1c3043c1cf0400d
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fb03200f8fcd33343cdcf34032
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f30ffb3fe03cccf3
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 1065465597
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3034ccdcf070c10f04fc130043fccff33f000c03f03fc00c1
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf30ffb3fe0fcf03e03fb032cf34fcd00fb0fe
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 1065489597
noncomputable def c2133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf0ff000f303c3cc03f000c0330ccc33f0
noncomputable def c2133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c343c1cf04fc103070c1cff0c013c04cc1
noncomputable def c2133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2133tll c2133tlr
noncomputable def c2133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c2133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c2133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2133trl c2133trr
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2133t⟩
theorem c2133tll_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tll.values = true := by
  decide +kernel
theorem c2133tlr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tlr.values = true := by
  decide +kernel
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2133tll c2133tlr (by decide +kernel) c2133tll_closed c2133tlr_closed
theorem c2133trl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trl.values = true := by
  decide +kernel
theorem c2133trr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trr.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2133trl c2133trr (by decide +kernel) c2133trl_closed c2133trr_closed
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 1065497597
noncomputable def c2134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c004c010c043fccff33f000c03f03fc0001
noncomputable def c2134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd303430dcc34fc100343c1c304cc1cf0700d
noncomputable def c2134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2134tll c2134tlr
noncomputable def c2134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec3c83f2cfc8332ccc8032cf34fcdc0c80f2
noncomputable def c2134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c2134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2134trl c2134trr
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2134t⟩
theorem c2134tll_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tll.values = true := by
  decide +kernel
theorem c2134tlr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tlr.values = true := by
  decide +kernel
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2134tll c2134tlr (by decide +kernel) c2134tll_closed c2134tlr_closed
theorem c2134trl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134trl.values = true := by
  decide +kernel
theorem c2134trr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134trr.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2134trl c2134trr (by decide +kernel) c2134trl_closed c2134trr_closed
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 1065505597
noncomputable def c2135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3043001cc00400c130ff00ffc000c00ff000ff0cffc
noncomputable def c2135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cdcc03430cdcc3343fc10cf0733c103f073fc1
noncomputable def c2135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c2135tll c2135tlr
noncomputable def c2135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3e00cf8c33e03cf8003e0ff373fcd300c8c03e
noncomputable def c2135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3cc3cc0ff30ffcccffe00ff8c3fe03ff830f3
noncomputable def c2135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2135trl c2135trr
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2135t⟩
theorem c2135tll_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tll.values = true := by
  decide +kernel
theorem c2135tlr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tlr.values = true := by
  decide +kernel
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c2135tll c2135tlr (by decide +kernel) c2135tll_closed c2135tlr_closed
theorem c2135trl_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135trl.values = true := by
  decide +kernel
theorem c2135trr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135trr.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2135trl c2135trr (by decide +kernel) c2135trl_closed c2135trr_closed
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 1065569597
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe33cc03e3ff703203f8c3d03043c10ff00300fc00fc3004cfd
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1065577597
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c03f00ff00c1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e0ff4ffdc0c80fe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 1065585597
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8cf300f8ffdc0c80fe30f40c10f043fc00c03f03004cfd
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 1129449377
noncomputable def c2139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3001c03300cccc3330ccf0000c0c030303c000cc
noncomputable def c2139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03733c10c03403c10030430c1cc30433c1
noncomputable def c2139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c2139tll c2139tlr
noncomputable def c2139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f8c332000f8c032ccc3403cd30f340332
noncomputable def c2139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cc0cf30f3cc30f3303f80cfe333fb30f3
noncomputable def c2139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2139trl c2139trr
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2139t⟩
theorem c2139tll_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tll.values = true := by
  decide +kernel
theorem c2139tlr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tlr.values = true := by
  decide +kernel
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c2139tll c2139tlr (by decide +kernel) c2139tll_closed c2139tlr_closed
theorem c2139trl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139trl.values = true := by
  decide +kernel
theorem c2139trr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139trr.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2139trl c2139trr (by decide +kernel) c2139trl_closed c2139trr_closed
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 1129449477
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3e33cf0323f37fcd00f83cd03070c1300403003f30fcf0073cd
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 1129489397
noncomputable def c2141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c03030ccc30f3000c0330ccc000c
noncomputable def c2141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334f0d0334fc103070c13304c0d
noncomputable def c2141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2141tll c2141tlr
noncomputable def c2141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3cb3f200fb0320f373cd3f37332
noncomputable def c2141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc033ccfb0fecffb033
noncomputable def c2141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2141trl c2141trr
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2141t⟩
theorem c2141tll_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tll.values = true := by
  decide +kernel
theorem c2141tlr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tlr.values = true := by
  decide +kernel
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2141tll c2141tlr (by decide +kernel) c2141tll_closed c2141tlr_closed
theorem c2141trl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141trl.values = true := by
  decide +kernel
theorem c2141trr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141trr.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2141trl c2141trr (by decide +kernel) c2141trl_closed c2141trr_closed
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 1129489597
noncomputable def c2142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0433cccf0c013cc003c00c0330ccc303c
noncomputable def c2142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3034f0d03373c1c304cc10f04fc1
noncomputable def c2142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2142tll c2142tlr
noncomputable def c2142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3cb3f200fb0320f373cd3f37332
noncomputable def c2142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cf0f333cc3feccf80fec3fb3fe
noncomputable def c2142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2142trl c2142trr
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2142t⟩
theorem c2142tll_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tll.values = true := by
  decide +kernel
theorem c2142tlr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tlr.values = true := by
  decide +kernel
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2142tll c2142tlr (by decide +kernel) c2142tll_closed c2142tlr_closed
theorem c2142trl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142trl.values = true := by
  decide +kernel
theorem c2142trr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142trr.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2142trl c2142trr (by decide +kernel) c2142trl_closed c2142trr_closed
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 1129505217
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c83f0d00f340fcd0030403c1000c030010fc04300d
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3033f830f3033cc0c3e30fc8cff2000f800fe
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 8809513217
noncomputable def c2144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc103070c13304c0100c303030c0f01
noncomputable def c2144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb3cd3f34ccd3c340cdc3343cd
noncomputable def c2144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2144tll c2144tlr
noncomputable def c2144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb33ec3fb03ec3cb3f200f833e
noncomputable def c2144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cff3ccccf3333cc00f
noncomputable def c2144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2144trl c2144trr
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2144t⟩
theorem c2144tll_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tll.values = true := by
  decide +kernel
theorem c2144tlr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tlr.values = true := by
  decide +kernel
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2144tll c2144tlr (by decide +kernel) c2144tll_closed c2144tlr_closed
theorem c2144trl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trl.values = true := by
  decide +kernel
theorem c2144trr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trr.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2144trl c2144trr (by decide +kernel) c2144trl_closed c2144trr_closed
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 21609513217
noncomputable def c2145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c2145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf340cd3f04c0d3c370cd
noncomputable def c2145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2145tll c2145tlr
noncomputable def c2145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb33e03fb0fe00fb03ecccb0f2cfc833e
noncomputable def c2145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfccf30ccf3333cccff3
noncomputable def c2145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2145trl c2145trr
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2145t⟩
theorem c2145tll_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tll.values = true := by
  decide +kernel
theorem c2145tlr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tlr.values = true := by
  decide +kernel
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2145tll c2145tlr (by decide +kernel) c2145tll_closed c2145tlr_closed
theorem c2145trl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145trl.values = true := by
  decide +kernel
theorem c2145trr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145trr.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2145trl c2145trr (by decide +kernel) c2145trl_closed c2145trr_closed
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 1129529477
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf300fbffdc0cbc3e0ff7c010307cfc00c0cfc3004ffd
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 1129569377
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf430fd0c0f403c103f04333d0c00403cc03f3000cc000c00ff00333000c1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3033cc03fe003f80cfe03ff8033203cc83ffd00ff433fd300c8003e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 1129569397
noncomputable def c2148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c043cccf30c013fc00cc00c03f0cfc30cc
noncomputable def c2148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f4f3d03f73c1c304cc10f04fc1
noncomputable def c2148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2148tll c2148tlr
noncomputable def c2148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03ec0cb3320ff73fd3ff70f2
noncomputable def c2148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2148trl c2148trr
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2148t⟩
theorem c2148tll_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tll.values = true := by
  decide +kernel
theorem c2148tlr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tlr.values = true := by
  decide +kernel
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2148tll c2148tlr (by decide +kernel) c2148tll_closed c2148tlr_closed
theorem c2148trl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trl.values = true := by
  decide +kernel
theorem c2148trr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trr.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2148trl c2148trr (by decide +kernel) c2148trl_closed c2148trr_closed
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 1129569577
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c130f43fc00c03f003f0c01
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 1129569597
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f043fc00c03f003f0c01
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e0ff4ffdc0c80fe
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 1129585217
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8cf300fb0320fc80fe0ff4c3d33f40c100c0c010f04ffd
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 8809593217
noncomputable def c2152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c2152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd3f04c3d3cf70fd
noncomputable def c2152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2152tll c2152tlr
noncomputable def c2152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803ecccb0f2cfcb03e
noncomputable def c2152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f3cff8cf30fccff3
noncomputable def c2152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2152trl c2152trr
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2152t⟩
theorem c2152tll_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tll.values = true := by
  decide +kernel
theorem c2152tlr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tlr.values = true := by
  decide +kernel
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2152tll c2152tlr (by decide +kernel) c2152tll_closed c2152tlr_closed
theorem c2152trl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trl.values = true := by
  decide +kernel
theorem c2152trr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trr.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2152trl c2152trr (by decide +kernel) c2152trl_closed c2152trr_closed
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 21609593217
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3d33f40c100c03f030043c1
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fec0c803e03f8cf3
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 1193449237
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cf03200f83fe03070c100c300c3004ccd
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 1193449257
noncomputable def c2155tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112000080493a356f82ca428f5be0b093a3d6f82ca42803b60b093a00ed82c0000000060290a000081c24e8000207290a356f82c
noncomputable def c2155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d20b7ae8f67481daba3d012676ae8f61482deba3d9d20001e8d40498007a359d20000080400000032018520001e8d61481daba3d
noncomputable def c2155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287070085633) c2155tll c2155tlr
noncomputable def c2155trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24e8f5bd70a90a356f5c224e8d5bd70a90a3d6f5c2000803b669a90a00ed5c222480000e0a90200003820008000123893a00ed5c2
noncomputable def c2155trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x126b7adf4c0499dab7d38520b7adf4e7482deb7d39d20001da4e1481dab7d30008f5be73804480076938520001da4e7481dab7d3
noncomputable def c2155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592902606) c2155trl c2155trr
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19778157117) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf5bdab780ed5bd676ac0038000), (unpackWindows 8 3 5 0x24e94850049ce90852002240020000), c2155t⟩
theorem c2155tll_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tll.values = true := by
  decide +kernel
theorem c2155tlr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tlr.values = true := by
  decide +kernel
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287070085633) c2155tll c2155tlr (by decide +kernel) c2155tll_closed c2155tlr_closed
theorem c2155trl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155trl.values = true := by
  decide +kernel
theorem c2155trr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155trr.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592902606) c2155trl c2155trr (by decide +kernel) c2155trl_closed c2155trr_closed
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19778157117) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 1193449337
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8cf3333703200f8c01030400c00c0c30c0300cd
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 1193449357
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c300c3004ccd
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 1193449397
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc13034c0100c3030c0300c1
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3fe30cf0fe00fb03e03f83fe
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 1193449437
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fec0cb0cd333403ec304c01030403c00c0c30c0f00cd
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 1193449457
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cf03200f83fe03070c100c303c3004ccd
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 1193449497
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc13034c0100c3030c0f00c1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3fe30cf0fe00fb03e03f83fe
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 1193449537
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cff30fc0ff0c01c0f33f03fc0cf000c30300fc00fc
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fe03f803ec0fb0fe3f343cdcf34c0dcf04fc13337032
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 1193449557
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe33cf03ec0c803e0ffb0c13304c0100c303c0304ccd
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 1193449597
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c303c3004ccd
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 1193457217
noncomputable def c2165tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x126001e8b493a000081d8520001e8b67480007a2d9d20000080400000032010000000060004480002018520000080690a000081d
noncomputable def c2165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d20d7b68f67481d6da3d012675b68f614835eda3da428f6be0d493a3daf83524e803ae0d690a2daf83524e8b6be0d61481d6da3d
noncomputable def c2165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820183865397) c2165tll c2165tlr
noncomputable def c2165trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24e8f6bdb0a90a2daf6c224e8b6bdb0a90a3daf6c2000803ae69a90a00eb6c222480000e0a90200003820008000123893a00eb6c2
noncomputable def c2165trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x126d7b5f4c0499d6d7d38520d7b5f4e74835ed7d39d20001d64e1481d6d7d30008f6be73804480075938520001d64e7481d6d7d3
noncomputable def c2165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 584776142) c2165trl c2165trr
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19786553917) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf6bd6d7b5ed3ada03ac0038000), (unpackWindows 8 3 5 0x24e94850049ce90852002240020000), c2165t⟩
theorem c2165tll_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tll.values = true := by
  decide +kernel
theorem c2165tlr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tlr.values = true := by
  decide +kernel
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820183865397) c2165tll c2165tlr (by decide +kernel) c2165tll_closed c2165tlr_closed
theorem c2165trl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165trl.values = true := by
  decide +kernel
theorem c2165trr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165trr.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 584776142) c2165trl c2165trr (by decide +kernel) c2165trl_closed c2165trr_closed
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19786553917) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 1193465217
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cc03ec0f83fec304ccd00c0c010307032
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 2473473217
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3c03c03e0ffb3fec304ccd00c0c010307032
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 8873473217
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f00f83fe33cc0cd3334c0100c0c300307032
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 15273473217
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cc03f0ffb03200fb3fec3370c10334c0100c0c300304ccd
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 21673473217
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f343c13034ccd3fc0c0100c0cf00fc00c1
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0ffb03333c803e03f8cf3
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 1193489237
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ccdc0c80fe0f04c01030400c00c00f00c30c0d
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 1193489257
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c030c3004ccd
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 1193489277
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc03e03c83f20ff8ccd3f34c0100c030c0307032
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 1193489297
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc3fe0fc803e03ccccd3f34c0100c030c0307032
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1193489337
noncomputable def c2175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc030f30003033000c303030c3330
noncomputable def c2175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cc13f040c1cc30c013c070c1
noncomputable def c2175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2175tll c2175tlr
noncomputable def c2175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb332c3c8fcd03370cd3337032
noncomputable def c2175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3fe33cf0fec0f833eccf83fe
noncomputable def c2175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2175trl c2175trr
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2175t⟩
theorem c2175tll_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tll.values = true := by
  decide +kernel
theorem c2175tlr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tlr.values = true := by
  decide +kernel
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2175tll c2175tlr (by decide +kernel) c2175tll_closed c2175tlr_closed
theorem c2175trl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175trl.values = true := by
  decide +kernel
theorem c2175trr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175trr.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2175trl c2175trr (by decide +kernel) c2175trl_closed c2175trr_closed
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 1193489357
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc30f3033cc003e00fc80ff200ff8c0320c3343ccd03004003000c303001003040332
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 1193489377
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc80c32330c83fcd0f33433cd300c800c10cc043f010c004003000c300f0c0f00430cd
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc30f303ff800f30f3cc0c3e33fc8003e30fc8c0f2333c803f203fc803fe
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 1193489397
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc8cc3230cc83fcd0f33433cd300c800c10cc043f010c004003000c300f0c0f00430cd
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc3cf3030cc30f300fcc03fe000f80c3e03fc8c0f2333c8c3f233fc80ffe
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
