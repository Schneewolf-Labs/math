import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c2070M : Machine 4 := unpackMachine4 8748645277
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a607bae15210a80f283c01527bae150a9a80f283c000000006000001eeb180000003c985130a80f283c
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d5e0001e78002800048e000a7bad238054800038284207bae15000000032810001758ca06af78000382
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307849963604) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6a001df793580007bca8560001ef2a10800f7aae015203deab8a9800f7aae4c2003deab80060007bca
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x842a03dd70ca9a80f75c34c2a03dd70d357800793f842a001df780028007927000003dd6ce157800793f
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308488660958) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291230836638) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bac0038000), (unpackWindows 11 3 5 0x1085530a953584209840a9842af4d5e02a40028000), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307849963604) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308488660958) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291230836638) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 8876645277
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8c3e0fcfc3200c030c03c40f2
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 8940645277
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8c3e0fcfc3200c030c03c40f2
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 7788645297
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30f8003030c0f100c000c0c33c32
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 7916645297
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2033c430323c0c80f0c000c0033000c3000f1
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c00cf0c33c00c30c0f8333e003f803c3
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 7980645297
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0c3003fc3200c030c03c4c3e
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 8108645297
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030cc3e3cf83c3f3cbc32fcc830c00c033003c7ff2
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 8172645297
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3233c833100c03300c300f1
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c0c3ffc8c3e3cf83c3
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 8236645297
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030cc3e3cf83c3f3c8332fcc80f100c030cf0cbff2
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 8300645297
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf0c0cf3e000c0c3ffcbf32f3c80f100c030cf0c8c3e
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 8556645297
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30f80f303c40300c33c32
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 8620645297
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c000cc03330c
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3ccc0f333fc3330f803330cc0f3
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 8812645297
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc7f0c00c030c3c300f1
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0f3333fcfe30fbc3e33f80f3
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 8876645297
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30f80f30fcfc3200c030c03c43f2
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 8940645297
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f30fcfc3200c030c03c4c3e
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 7724645337
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fff230f8f3ef0cbf3200c030c03c7cf2
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 7724645357
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333cc3ef3cbff23cf8f3230cbc3200c40300cc030c03c7f32
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 7788645377
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80c3fcc8032f0c830c00c000c03c7cf2
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 7916645377
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc323ccbf3203c403200c03300c30c32
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0cf8f3effc803e30f80c3
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 7980645377
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf030cc3e3cf800ff3cbc32fcc80f100c030c00cbff2
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 8108645377
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80c3fcc8032f0c830c00c033003c7cf2
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 8172645377
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200cbc32fcc833100c03300c300f1
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3e3fcbff230f80c3
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 8236645377
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80c3fccbc320cc80f100c030c00cbcf2
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 8300645377
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccf000cc3e3cf8303f3cbc32fcc80f100c030c00cbff2
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 8428645377
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803230cbc320c30f0c00c033030300f1
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333cc3ef3cbff200f8f3e
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 8556645377
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cfc32fcc80f100c030c00cbcf2
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 8620645377
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c0f330f8f3e303fcf2f0cbf3203c4030003030c00cbff2
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 8748645377
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf2f0c803230c8f3203c4f0cfc303f000c03300c303f1
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccf3ff8cfef3f8f3e30fbc3efcfbffe
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 8812645377
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff23cc8c32f0cbf320fc7f0c03c430c00c03303c30032
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccf3ff8cfef3f8f3e30fbc3efcfbffe
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 8876645377
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf3cfbff230f80f3f3cbc32fcc80f100c030c00c83f2
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 8940645377
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03ccc3e3cf83f3f3cbc32fcc80f100c030c00cbff2
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 7788645397
noncomputable def c2101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e000fc32fcc830c00c033003c7cf2
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2101t⟩
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  decide +kernel
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 7852645397
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f3200c433100c03300c300f1
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf30f8f3ef3c8ff2ffc8003
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 7916645397
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf20cc8f32fcc803230c830c00c033003c7c32
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c3033cccf0cf8f3effc803e30f8003
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 7980645397
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbcf2ffc8c3e03c7c3200c03300c33f32
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c00f0c0c0c30f0c30f
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 8108645397
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf30f8f3e000ff32f3c80f100c030cf0cbff2
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 8172645397
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32f0c803100c03300c300f1
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333cf3ef3cbff230f8003
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 8236645397
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccf3cfbff230f8003fccbc320cc80f100c030c00cbcf2
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 8300645397
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf30f8f3e000ff32f3c80f100c030cf0cbff2
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 8492645397
noncomputable def c2109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f8033fcc80f1f0c8c3100c030c3cc7cf2
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2109t⟩
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  decide +kernel
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 8556645397
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333cf3effc8c3e00cff32f0c8f3203c40300cc030c30cbcf2
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 8620645397
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8f3ef3cbc32fccbff2fc3030c3c30c0c00c000cf0300f1
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccf003fcf3ffccf3330cfc33fcccc0f
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 8748645397
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2f0c80f10fc7f323c33c0c0c3000c00c00f03033f0c
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccf00ccffefff8cfe3cfbf3ef3f800f
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 8812645397
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf30f8f3e00cff32f3c80f100c030cf0cbff2
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 8876645397
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf3cfbff230f8033f3cbf3203c80f100c030cf0c83f2
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 8940645397
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03ccf3e00cc3f3ffcbf32f3c80f100c030cf0c8c3e
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 7724645457
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0c8c3ef0f80f133c4f3c00c033cfcf3cf1
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 7724645477
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf30f8ff2ffc8f3e33cbc32fcc833c00c033003c7cf2
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 7788645497
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333fc3ef3c7c3230f8c03
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 8108645497
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30f8cc303c40300cf3c32
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 8236645497
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c80f100c03300cf3c32
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3ccc330f833e3cf8fc3
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 8300645497
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3f0cf3e330c30fffcbf32f3c80f100c033cf0c8c3e
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 8556645497
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0f8cf3f3cc0f1f0c8f3c00c033cfcf0c3e
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 8620645497
noncomputable def c2123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf33ccc3ef0cfcf303c4f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  decide +kernel
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 8748645497
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc3e33cc0f100c033c0ff3c32
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 8876645497
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230fbf3c00c033c3cf00f1
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fffef3f83fe3ff8cf3
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 8940645497
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf33ccc3e3cf8ff3f3cbc32fcc833c00c033003c7ff2
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 7724645537
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3203c43f13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cffefffbccf33f8f3efcf8c3ef3cbff2f0fbcfe
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 7724645557
noncomputable def c2128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fff230f8f3ef0cbf3200c033c03c7cf2
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  decide +kernel
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 7788645577
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333cc3e0fcbff23cf80f2f0cbf320ff00300cf00fc03c7cf2
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 7916645577
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03cbcf2ffc80f1f0c8f3c00c033cfcf3f32
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0f0cccff33c3fe3ff8cfefcf80fef3fbffe
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 7980645577
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3c3c330f8f3e033fcf2fcc80f203c40300cc033cf0cbff2
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 8108645577
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f83c303cbc32fcc833c00c033003c7cf2
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 8172645577
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0cbf3203c833100c03300cf00f1
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3e3fcbff230f83c3
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 8236645577
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf3cfbff230f80c303c8332fcc80f100c033cf0cbcf2
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 8300645577
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf000cc3e3cf8303f3cbf3203c80f100c033cf0cbff2
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 8428645577
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230f80f2f0cbf32f3c8cfc3ff0f3c00c033cfcf00f1
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83f3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 8556645577
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03cbcf2ffc80f1f0c8f3c00c033cfcf3f32
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c3f3333fccff3f8ffefcf80fe33fbffe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 8620645577
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e0fcff3203c80f100c033cf0cbcf2
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 8748645577
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230f80f2f0cbf32f3cbf3c03c433c00c03f03cf03f1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33fcfe3ff80fe3cfbf3e33fbffe
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 8812645577
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3efcc80f2f3c80f10fc4f3c00c033cfcf3c32
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33fcfe3ff80fe3cfbf3e33fbffe
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 8876645577
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f83f3f3cbf3203c80f100c033cf0c83f2
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 8940645577
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e0fcff3203c80f100c033cf0cbcf2
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 7788645597
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e030fc32fcc833c00c003c03c7cf2
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 7916645597
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf203c4c3200c03300cf3c32
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0cf8f3effc803e30f80c3
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 7980645597
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf003cf3e030c30fffcbf32f3c80f100c033cf0c8c3e
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 8108645597
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e030fc32fcc833c00c033003c7cf2
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 8172645597
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc32fcc833100c03300cf00f1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3e3fcbff230f80c3
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 8236645597
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e030c332fcc80f100c033cf0cbcf2
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 8300645597
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c0cf3e000c0c3ffcbf32f3c80f100c033cf0c8c3e
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 8428645597
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333cf3effc8c3e03cff3203c7c320cf00300cc0c3c3cf3cf2
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 8556645597
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf30f8f3e03cff32f3c80f100c033cf0cbff2
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 8620645597
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf03ccc3e3cf8c0ff3cbc32fcc833c00c003c03c7ff2
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 8748645597
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf320fc7c32f3c8f3cfcf03f000c03300cf00f1
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33cffefff8cfe3cfbf3ef3f80f3
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 8812645597
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3ef0cbf32f3cbf3c03c433c00c03303cf03f1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33cffefff8cfe3cfbf3ef3f80f3
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 8876645597
noncomputable def c2155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03ccc3e3cf83f30fcbf32f3c80f100c033cf0cbff2
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2155t⟩
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  decide +kernel
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 8940645597
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c0f330f8f3e0fcff32f3c80f100c033cf0cbff2
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 9388669217
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf30f83f2ffc8f3e03cbc32fcc80f100c03300c37cf2
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 9004693217
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fff230f8f3ef0cbf3200c00f10c37cf2
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 9388709217
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80c3fcc8032f0c80f100c03300c37cf2
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 10028709217
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f3230cbc32fccbf0d0c34f0d03c40300fc03310fc4032
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf03cc0cff33cffe33fbcfe3cf803e30fbc3efcfbffe
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 9388717217
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf30f8f3e000ff32f3c830d00c00f1f0cbff2
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 10028717217
noncomputable def c2162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0fc400d303433100c00f000c40f1
noncomputable def c2162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc323c37f0d30c8f32
noncomputable def c2162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2162tll c2162tlr
noncomputable def c2162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c2162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf303fc0f033fccf
noncomputable def c2162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2162trl c2162trr
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162tll_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tll.values = true := by
  decide +kernel
theorem c2162tlr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tlr.values = true := by
  decide +kernel
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2162tll c2162tlr (by decide +kernel) c2162tll_closed c2162tlr_closed
theorem c2162trl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162trl.values = true := by
  decide +kernel
theorem c2162trr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162trr.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2162trl c2162trr (by decide +kernel) c2162trl_closed c2162trr_closed
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 9004733277
noncomputable def c2163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc7ccc3f33fcc3fc3ff000c0cf0f3c0ccc
noncomputable def c2163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7f3d0ff73fd0cf733dfcc40f1c3c4f3d
noncomputable def c2163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2163tll c2163tlr
noncomputable def c2163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe3fcbff2f0c8cf2f3cb03e
noncomputable def c2163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf3ffbffe033fccf
noncomputable def c2163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2163trl c2163trr
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2163t⟩
theorem c2163tll_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tll.values = true := by
  decide +kernel
theorem c2163tlr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tlr.values = true := by
  decide +kernel
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2163tll c2163tlr (by decide +kernel) c2163tll_closed c2163tlr_closed
theorem c2163trl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163trl.values = true := by
  decide +kernel
theorem c2163trr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163trr.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2163trl c2163trr (by decide +kernel) c2163trl_closed c2163trr_closed
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 9004733297
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333c3fdf0c8c3e30c40f100c0cf0333033d
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 9388789217
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f83c303cbc32fcc80f100c03300cf7cf2
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 10028789217
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230f80f2f0cbf32f3c833d3cf40f100c03f00fc7f3d
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33fcfe3ff80fe3cfbf3e33fbffe
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 9388797217
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e030fc32fcc80f100c03300cf7cf2
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 10028797217
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff233cbc32fccbcf23cf43f10cf433100c03f003c7f3d
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cffffbcfe3ffbf3ef0f8f3e33f80f3
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 10348645257
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbf320cc8f3233c8c3203c43f100c4030003030c0cc7c32
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0c3033fccf3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 10348645337
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20ccbf3233c80f100c000c0c33c32
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3effc8c3e0cf80c3
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 10348645457
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8ff2fccbc320cc8cf233c4f3103c433c00c003c30c4ff1
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf030cccf0f3ff3ef3f833e30fbc3e3cfbffe
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 10348645537
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ef3cbf3233c8ff2f0c80f10fc403c00c00f00cf0332
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf030cccf0f3fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 10412653217
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2fccbc320cc8cf200340f10fc40f000c03300fc030d
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0c3333c3cf3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 10412693217
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20ccbf3233c830d00c00f10037c32
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3effc8c3e0cf80c3
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 10412773217
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ef3cbf3233c8ff2f0c803d0cf40f100c00f00fc4332
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf030cccf0f3fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 10668645217
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc3200c033003c4332
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3effc8c3e0cf80c3
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 10732645217
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc3200c033103c4332
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3effc8c3e0cf80c3
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 10988645257
noncomputable def c2178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc733103c70f13c33f0c00c0c0cf033031
noncomputable def c2178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf23fcbff23ccbf32f0c8332ccc8cf2
noncomputable def c2178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2178tll c2178tlr
noncomputable def c2178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccffefff80f3fcf8cfe0cfb33e3cfbcfe
noncomputable def c2178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c2178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2178trl c2178trr
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2178t⟩
theorem c2178tll_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tll.values = true := by
  decide +kernel
theorem c2178tlr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tlr.values = true := by
  decide +kernel
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2178tll c2178tlr (by decide +kernel) c2178tll_closed c2178tlr_closed
theorem c2178trl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178trl.values = true := by
  decide +kernel
theorem c2178trr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178trr.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2178trl c2178trr (by decide +kernel) c2178trl_closed c2178trr_closed
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 10988645337
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c8332fcc8f0c00c000c30300f1
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3c33e3fcbff230f8f3e
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 10988645457
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8ff2fccbc320cc8cf2f3c7f3103c4f3c00c0c3cf0c7ff1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf03ccccf0f3ff3ef3f833e30fbc3e3cfbffe
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 10988645497
noncomputable def c2181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f23c3c8f032fc0c80f32fcff3fffc000c03f3cfc3f000f1
noncomputable def c2181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf8303e3c0fbf03e0ffc8fff20cfc8f3f2fcfcbfff2
noncomputable def c2181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2181tll c2181tlr
noncomputable def c2181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c0cf33cfccfff30fcf8ff3e3ccfbf33e03cfbff3e
noncomputable def c2181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cf3c33ff0cf00f3ff3cf
noncomputable def c2181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c2181trl c2181trr
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2181t⟩
theorem c2181tll_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tll.values = true := by
  decide +kernel
theorem c2181tlr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tlr.values = true := by
  decide +kernel
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2181tll c2181tlr (by decide +kernel) c2181tll_closed c2181tlr_closed
theorem c2181trl_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181trl.values = true := by
  decide +kernel
theorem c2181trr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181trr.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c2181trl c2181trr (by decide +kernel) c2181trl_closed c2181trr_closed
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 10988645537
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff233c8332fccbcf20fc40fc03c4c3c00c03f03cf3c32
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0f3333c3cf3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 11052653217
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8332fcc8f0dffc4c0df0cbcf103c4cf1c3c0030c0c3330cfc0ff1
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fffe03cfccffcf833e3cf8c3e3fcbff2f0fbcfe
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 11308645217
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f8ff233cbcf2ffcbc320cc80f100c03f00fc7f32
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cffefff8cfe3cfbf3ef3f80f3
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 11372645217
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ef3c8ff2ffc8332fcc83f100c00f1f0c8cf2
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cffefff8cfe3cfbf3ef3f80f3
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 11948645217
noncomputable def c2186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3cf80030c3fcf2ffcbc3200c00f1fcc8c3e
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2186t⟩
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  decide +kernel
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 12012645217
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8f32fcc8c3200c003103c7c32
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333c30330f8f3e000c30f
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 12268693217
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333cf3effc8c3e00cff320337c323cc003030c033003c7cf2
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 12268773217
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ef0f8f3effcbf32f3c8c3e03f40f10fc4f3000c0c300fc3c32
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccff03c00f303fffef3f8ffe00cc30f
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 12588645217
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e33fbc3effc8c3e3cfbc32fcc80f100c00f00fc7cf2
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c0333ffbffe003c30f
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 12652645217
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3cf80330c3fcf2ffcbc3200c00f1fcc8c3e
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 15148645277
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc00c3c0c0f30fcc
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ff0fef0c8c3e03f8cf3
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 14636645297
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ec00c0ff03c4c3200c0c0cf033c32
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 14124645337
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3230fbc0c00c000c30300f1
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 14124789357
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03f8c3d00c3c0c03c7c32
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 14124789397
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3f7c3230f80f100c3c30f030cfd
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 14124709437
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf337c3233f3cfc00c3c30f0f00f1
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3e30f833e3cf8cff
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 14124789437
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33fbcfe3ff8c3ef3f7c3203c4030f0c3c3c33f7c3e
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 14124797437
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3230fbcff33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 14124645537
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fccfef0c8c3ef0fbcfe
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 14124789557
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cfef3f8ffe30fbcfdf0c80f100c3c3c33f7c3e
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 15404693397
noncomputable def c2202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c8c3e00fc0f100c0c0c30c7c0d
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2202t⟩
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  decide +kernel
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 15404693577
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03fbc0d00c0c3c03c7c32
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 15404773397
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffcfccff0cfcc3ef0f8f3ff0f4cf1f3c7ccc00c0ccc03c7c32
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 15404773577
noncomputable def c2205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cfef3f8ffe30fbc3df0cbcfc00c0cfc03c7c3e
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2205t⟩
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  decide +kernel
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 18348645277
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb0f2f3cbf32f0cb33203c80f13c33f0cf0300300cc0c0c0c33032
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fff0fc3f33fc3c3330fcc3f00fff230f8f3efc0cfc3
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 18348645337
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef00fc3ff0300f100c000c3033c32
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 18348645377
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3f00f8c32f0cbc0c00c0c0c03c4c3e
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 18348645397
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff00fcc03f00cc3f30f80f1f0c8c0c00c000cf030003
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 18348645537
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffef00fc3f33fbcfef0c8c3ef0f8ffe
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 18348645577
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00ccfef3fbc3ff0fbc3230fbc3c00c0c3c03c40fe
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 18348645597
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3230fbc3c00c0c3c03c7c03
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 18668701217
noncomputable def c2213tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7dea38ea3c1f7ac63a8f07dea3d463a1f7ac7518e87dea01ea3c1f7a8e318e87deb18c63a1f7a80038e80000000060337480001807dea01c63a1f7aea318e8
noncomputable def c2213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbea31d5503ee3d475540fb8071d5503ee38c75540fbc631d550001ae71854b9b8003d250000000ca04000738c2810001ae70a04000475ce3d
noncomputable def c2213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163298511088) c2213tll c2213tlr
noncomputable def c2213trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e6e000120c0006b93797000bae726c80028f5c9f2000b1d727c80028f5ce6501560000e08007c63ae5d017201eb9740078e3ae5d001fa8eb974002800058e
noncomputable def c2213trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfb8f5caf303ef1d72bcc0fb8e3aaf303ef18eabcc0fbea3aaf3001f1d72f3c007eb9cbcf01720002e7c0028007caf001e3d72f3c0fb807aaf3
noncomputable def c2213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 121190295) c2213trl c2213trr
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67586301269) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ae723ae0f5cd47518e871d007a8ea23d47518c6311c6201c40018000), (unpackWindows 6 3 5 0x5c973703ee003c0028000), c2213t⟩
theorem c2213tll_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tll.values = true := by
  decide +kernel
theorem c2213tlr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tlr.values = true := by
  decide +kernel
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163298511088) c2213tll c2213tlr (by decide +kernel) c2213tll_closed c2213tlr_closed
theorem c2213trl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213trl.values = true := by
  decide +kernel
theorem c2213trr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213trr.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 121190295) c2213trl c2213trr (by decide +kernel) c2213trl_closed c2213trr_closed
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67586301269) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 18668709217
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c8cf2f3c8ccd00c3c3003c7ccd
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3cfbf3ef0cccff
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 18668781217
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffef0f8cfef3fbffe
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 18668789217
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f8cfd00c3c3003c7cfd
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 18668797217
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 18988645337
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbf32ff33ccc3f300f1fc3030c3c30c0c00c000cf030ccc
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3ccf3effc8c3ef0cfff3
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 18988645377
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e33cbcf230f80f100c0cccf333c32
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffcfbc33f0ffcff
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 18988645397
noncomputable def c2220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c00f033303cc
noncomputable def c2220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3efccbcf2ffcbc3e
noncomputable def c2220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2220tll c2220tlr
noncomputable def c2220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3cc3333ffbffef0cff33
noncomputable def c2220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2220trl c2220trr
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tll_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tll.values = true := by
  decide +kernel
theorem c2220tlr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tlr.values = true := by
  decide +kernel
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2220tll c2220tlr (by decide +kernel) c2220tll_closed c2220tlr_closed
theorem c2220trl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220trl.values = true := by
  decide +kernel
theorem c2220trr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220trr.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2220trl c2220trr (by decide +kernel) c2220trl_closed c2220trr_closed
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 18988645537
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffef0f8cfef3fbffe
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 18988645577
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfe30fbc3e03c403033f3cfcf0cbcfe
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 18988645597
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3230fbcfc00c0cfc03c7c33
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 20524645237
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3230f83cc00c000c03300f1
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 20524669257
noncomputable def c2225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f333cc3f30ff000c03f0cfc3ff0
noncomputable def c2225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f34ff1c3c43f1cfc7ff1
noncomputable def c2225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2225tll c2225tlr
noncomputable def c2225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3f803eff34c32f0c8c3e
noncomputable def c2225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffffe0ffb3fe3ff80ff
noncomputable def c2225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2225trl c2225trr
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2225t⟩
theorem c2225tll_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tll.values = true := by
  decide +kernel
theorem c2225tlr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tlr.values = true := by
  decide +kernel
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2225tll c2225tlr (by decide +kernel) c2225tll_closed c2225tlr_closed
theorem c2225trl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225trl.values = true := by
  decide +kernel
theorem c2225trr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225trr.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2225trl c2225trr (by decide +kernel) c2225trl_closed c2225trr_closed
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 20524677257
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7fcc03c70f10f333cc00c00f0c3c0fcc
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccfef3f803ff0c8c3effc40cdc337c3e
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 20524645277
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f80fe03c40300f33c32
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 20524653297
noncomputable def c2228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc3fc3ff003303f000c00f0c3c33f0
noncomputable def c2228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f1cf30fccff330f1
noncomputable def c2228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2228tll c2228tlr
noncomputable def c2228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30fbc3e33fbfcd0f373cd3f37c32
noncomputable def c2228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfffcff0fff0fffff803f03fccff
noncomputable def c2228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2228trl c2228trr
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tll_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tll.values = true := by
  decide +kernel
theorem c2228tlr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tlr.values = true := by
  decide +kernel
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2228tll c2228tlr (by decide +kernel) c2228tll_closed c2228tlr_closed
theorem c2228trl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228trl.values = true := by
  decide +kernel
theorem c2228trr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228trr.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2228trl c2228trr (by decide +kernel) c2228trl_closed c2228trr_closed
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 20524709297
noncomputable def c2229tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b34ae3ba740000000ca07b3480fba74ecd2b8fd74005480fba740152b8ee9d005480ff5d0ecd203fd74000000fb614000000006000002e3b180000003fd6c0054ae3f5d0
noncomputable def c2229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x269e800099e000a03fd2b80007d76796000a0001238002ae3b48e2a7a00026793d9c7ebb2501520000e093d99febb2500007faca040029febb25000b1faec953d98000382
noncomputable def c2229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74855041) c2229tll c2229tlr
noncomputable def c2229trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54fd71eee0152001fbf8007c7eb8da001e7fae3693dc9feb8da4f731fae36a69ec7eb9c62a7bf5db33a69e9feb9c64f66b8fd2b8a9e9feb9c62a7b1fae71a69efd76cce
noncomputable def c2229trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a69f5c7fbe69a7d71fef0018001ffbca9a0007fef9a68001ffbe69e8007dcf2a7bf5c779c0007d71dbfecd3f5c7bf80028007da72a7a001f73e69efd71de7
noncomputable def c2229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4068542021374) c2229trl c2229trr
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1364055815342) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5c7e03fd71dfd718fd67fac0038000), (unpackWindows 7 3 5 0x134f4a9ea7b3ecd202a40028000), c2229t⟩
theorem c2229tll_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tll.values = true := by
  decide +kernel
theorem c2229tlr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tlr.values = true := by
  decide +kernel
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74855041) c2229tll c2229tlr (by decide +kernel) c2229tll_closed c2229tlr_closed
theorem c2229trl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229trl.values = true := by
  decide +kernel
theorem c2229trr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229trr.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4068542021374) c2229trl c2229trr (by decide +kernel) c2229trl_closed c2229trr_closed
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1364055815342) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 20524733297
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0fc43fdff303cc3f300f13330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff33fc0ffc3ffcfffffbcfe3ffbc3ef0c8c3e33fb03f
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 20524789297
noncomputable def c2231tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0405480fba747c5203ee9d331480fba74015203fd741f1480ff5d00000000060000000fb614000003fd6c331480ff5d0
noncomputable def c2231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a7a0002678002800048e0001f5dde58a9e800099ece627faee940548000382000a7faee940f89febba57e627faee953d98000382
noncomputable def c2231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33469057) c2231tll c2231tlr
noncomputable def c2231trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e727fae37b39cfd77cc6001e7fae3780fc9feb8de001ff5df3180fcfd77cc603e203fd2b9f9880ff4aece6203fd2b9f9cfd77cc6
noncomputable def c2231trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x229a0007fef8a7a001f73c0060007fef2a68001ffbc0028007da70152001fbf9f148007efecc52001fbf8a9e8007dcf
noncomputable def c2231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546736933086) c2231trl c2231trr
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672134318) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1fe7fac0038000), (unpackWindows 14 3 5 0x229e953dce72fce40fce7317e6207c4007e6297c5202a40028000), c2231t⟩
theorem c2231tll_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tll.values = true := by
  decide +kernel
theorem c2231tlr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tlr.values = true := by
  decide +kernel
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33469057) c2231tll c2231tlr (by decide +kernel) c2231tll_closed c2231tlr_closed
theorem c2231trl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231trl.values = true := by
  decide +kernel
theorem c2231trr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231trr.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546736933086) c2231trl c2231trr (by decide +kernel) c2231trl_closed c2231trr_closed
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672134318) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
