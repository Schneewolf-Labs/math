import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c0M : Machine 4 := unpackMachine4 1669447287
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80ce000c03100030000030c31
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 2309447287
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73c0003030c03030c00003000cc003c0
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f30fccc0f03380330cc4f3103c8333
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1285447327
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2033803100030000030c31
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1669447387
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80ce000c03100030000030c31
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1733447387
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80ce000c03100030000030c31
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 2309447387
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303c0f20cc4f310338031003030c0300000c003300c300c31
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1285447527
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0338c0f3cc4c310cc40f20cf30c000f330000030000300031
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1669447587
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f030cc0f03c8c313cc40ce0cf30c000f03000003000cc00031
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1733447587
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f030cc0f03c83313cc40ce00c403c0cf33000003000c300c31
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 2309447587
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf33c000f30c00003000cc003c0
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c0f230c43313cc40ce
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 2312679207
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc73c000c4c3103030c00003000cc003c0
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f30fccc0f0338033003430d03c8333
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 2504679207
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303c0ce00cc0f330c400d000300000c40f2
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1288695207
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f20338c31000300000c400d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 2376711207
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f33ccff3033833203c8c330f3400d0334031000300030c4032
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1672719207
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80ce000cc31000300000c400d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2312719207
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303c0f2003430d033833100c4c310300000c003300c300f31
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 2504719207
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303c0ce00cc0f330c400d000300000c40f2
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1288775207
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0338c0f0cf4f3100f40f230c70c000c730000030000300331
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1672799207
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f030cc0f03c803d0cf40ce30c70c000c43000003000cc00f31
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1736799207
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f030cc0f03c803d0cf40ce0cc403130c73000003000c300f31
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1864799207
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0c3303c00303c80ce0c0c03d30c4f31c300000c00330000c433d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 2312799207
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c0f23cc403d0cf40ce
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 2504799207
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0ce03cc3f330c403d000300000c40f2
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1675847287
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f00380ce000cc3100c800c000300000c40f2
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1675847327
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200380ce00c4c3100030000030032
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1675847347
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200380ce00c4c3100030000030032
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1675847387
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f00380ce000cc3100c800c000300000c40f2
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 1675847527
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc433c00c4c3103030c00003000cc0003c
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cf03330cc0f0c380ce0cc80f20038c03
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 1675847547
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4c3103c703c000300000f0031
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc03303c0ce03c83f200383ce
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1675847587
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3100c833c00c4c31cc030c000030000c0003c
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0c3330cc0f0338c0303c800e0c38f03
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 1739895207
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200380ce30c400d000300000c4032
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 1739975207
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf4c310cc4f3103030c00003000cc00031
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cf03330cc0f0c380ce0cc80f20038c03
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 1739999207
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d00c83313cc403dc3000310003000cc00c31
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0c3330cc0f0338c0303c800e0c38f03
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 2315847327
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc80c310f0c4003100f300fcc0c0c400cc03c00cf0000c00000030000cc0030c000ccc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03c3ff30c03c3cf30fccc30f30cfcc3c3300338303300038033203cc800f2030383333
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 2315847347
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3130c4331cf330cc0f30031cc333c0c0333000003000c3000cc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303ccf33fccf0f30cc30e03383f20cc80f20038f33
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 2315847387
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4c310cc73ccc3303cc00c730ccf0300c0300000c003300c3000cc
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf3fccf3333ccc0f30cc30e03383f20cc80f20038333
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 2315847547
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403130c4cf103f30fc0003000c0f33fc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc33303cccf00380ce00c80f20fc83ce
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 2315847587
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4c310cc73fcc3f03fc00c733ccf0303cc300000c0033000f000fc
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf3fcccf30fccc0f30cc30e03383f20cc80f20038f33
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 2379895207
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc803cd03f3400cd030c43c3103334003103c00cf0000c00000030000cc0030c003031
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03c3ff30c03c3cf30fccc30f30cfcc3c3300338303300038033203cc800f2030383333
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2379903207
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200cc4333100334003100000c000303003031
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c30330c03c00ce033c8000e00c380cce
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 2379911207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f33ccff303380f20038c3300c80cd0f34031000300030c4332
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 2507847327
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf00380ce30ccc3100c800c000300000c40f2
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 2507847527
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8303100cc4333130300003c00000c000003000031
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0c0cc300f0cc3c00ce033c8000e00c380cce
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1301447207
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3cc40f2033b0c000c43000003000cc00c31
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 1304647207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3cc40f2033803130c73000003000c300331
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 1371847247
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31c0c4c31f0c700ccc333000003000c300031
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23ccbf3203cbc320ccb03203c403230cb332
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecc38f0efc38c0ef03800e0fcb3f2c03830e
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3cccf303fc0f3c3ff03330fc03f338c033c0fcc3
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 1371847447
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33320c0c7303100ccbc03c00000c000300f00031
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c30cf0c3fc30cc0cefccc800f20033bc0ce
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1435863207
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc8f332f003403320ccc83031cc0c4003100000c000c00c4c00d
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03c30c33c30ff0c300338c0ce003c8c0f2f03cbc0ce
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1435879207
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3320cccb333230cc80332c0ccbc332300343031cc0c4003100000c000c00c7c00d
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300ffc30c300fcc30f00030c30cf0c33033800cec0338c0f2003cb00f2f03cbc0ce
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1435895207
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc0f0cc80f20338c310034c00000300000c700d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 1435903207
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20338cc330c700d000300000c4332
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1435935207
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30c03c0332003c800ce000c4303100000c000cc000c03d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1435943207
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332300f7c03d00cc8303100000c000000c73031
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c30cf0c3fc30cc0cefccc800f20033bc0ce
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1435975207
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331330003130c40c00003000cc030c0
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0338cc3303c332c0f433dccf40f2
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1435983207
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccc33f0c0ce0cc80f20f3b0fd3fc703d30c4000c00003133c73fd
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1435999207
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20338cc330c703d000300000c4332
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1499847207
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100c8c31f0c4f31c3000310003000cc03031
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf2ccc8f3230cbc320ccbf32
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bf0e033b0ce0c3b30ec038c0ef038f0e
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ffc0ccc3300fc033c0fcc3
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1563847207
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f310cc4c31f0c733100c40c0c3003000003000cc03031
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f303300c003c00fc0333380cec338f0e0c3b30efc3bcce
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3fcc3003f0c3fc0c0c3330f00f
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1691847247
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3100c70313c3030ccc33f0c303000cc0333000003000c303c0c
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23ccbf320cc8c32f0cb33200c80f1c3c4f310cc7331fcc7032
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce3c3bf0e0c38c0ef03b30e0038ff2ffc83f233cbcf2cfcb00e
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3cc0ff03ff0f330cf03fc0cc03333bccef00fcc3
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1691847287
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0ce0cc80f2030cc310c30031cc00000c000300c300f31
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1691847327
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033833203c8cc330c430c00c73000003000c300f31
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1691847347
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033833203c8cc330c430c00c73000003000c300f31
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1691847387
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f033833203c800330c430c00c73000003000c300f31
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1691847527
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0f23cc43320338c310cf00310300000c003300c300331
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1691847547
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc73fcccf30fc00c73c0c0f33000003000c30033c
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f330cfc33c3c3f2033833233c4ff103c83ce
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1691847587
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0ce0cc80f2030cc310cf0031cc00000c000300c300f31
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1755855207
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0f20c34332033833100c4c310300000c003300c300f31
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1755871207
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20338cc330c430d000300000c4332
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1755879207
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0ce0cc80f2030cf3130c4331c300000c00330000c430d
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1755895207
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033833203c8cc33cc403130c73000003000c30030d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1755903207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033833203c8cc33cc403130c73000003000c30030d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1755919207
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f033833203c80033cc403130c73000003000c30030d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1755951207
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7c313cc7f31c3000310003000cc00c31
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbc320cc8f32fcf4032f0f433d3cf4c32
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338f0efc380ce303bc0e33cbcf2003830e
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ffc0ccc3300fc033c0fcc3
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1755975207
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0f20cf4332033833100c4c310300000c003300c300f31
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1755991207
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033833203c8cc33cc403130c73000003000c30033d
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1755999207
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0ce0cc80f2030cf3130c4331c300000c00330000c433d
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1883847207
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c0ce0cc80f2330c33100c4c310300000c003300c300f31
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2011847327
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc0f0cc80f2033bc0c00c400c00030003030c31
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 2011847387
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20338cf300c4c310003000f030332
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 2011847527
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0cf033000003000c303c3c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0ce33ccff33cc433200c4c310cc40f2
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 2011847587
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf03c80ce33cc03130c703c0003000f0f0332
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 2075855207
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00d030c8f0f13cfc4fff1000c4303100000c000f0000f031
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c03c3fce0cccc3f330033830ce003c8030e03c3833ce
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 2075863207
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8dc8e080004b1238200015c48e0807b800866d01ef2ad6b8407bd6b5ae100000114e0807b8b72ae13de2000b6e40038008db900000008a040000000100bc5c000040007700004083dd8000168407bee55ae1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3811bbcb000f2ae2f2c003d6b8bcb3de20001cbc003d6b5c5e000e0009c5c003ee58bcb000fb95717807b805b946000e2dcb178000011b91e00012ae247800056b891e01ee002e2c8003cab5c5e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115706142) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x236016eb5c4ab8dcb15ad655aee5516e400200010000), (unpackWindows 4 3 5 0x1ee7bc40038000), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115706142) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 2075871207
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f25bdefa407cdf54be901f202defa407cea97be900000008a04003800aec100000000400078000050873520000a0733c8005be9
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5efaa1e0000aed0e080006a9aa1e00014bea878000535438201f37bdefa407c800a77500000114e080005f54382
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33507212265) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x396f7d66000f7d53598f9980b7d66000faa5f59807c97549bacb9a0017498f9700006aa3e5c02ea8d807c96faa4e
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3815dcd3000e5beb34c003d2facd3000f7beb34cf9980bacd3000f7bdf59b2e68000483000e000a05c003ea9acd3
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1026522470) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432094) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x2bb7bea97d16fad53402eaf7bd2f72defaa5c05bdf54001400140010000), (unpackWindows 6 3 5 0x7c9f333e5d97340038000), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33507212265) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1026522470) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432094) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 2075879207
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8f00dfc034303100000c000000c73031
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c30f3fc3cfc0cefccc800f20033bc033
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 2075903207
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc0f0cc80f2033800d3034031000300030c7c0d
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 2075919207
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20338cf330c7c0d000300000c4332
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 2075935207
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c03c0332003c800ce000c4303100000c000fc000f03d
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 2075951207
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12bea8780002bb43820001496a8780004b5438201f20029fd4000004538200017d50e0807ccaf7be901f3aa4afa407cd257be900000008a04000000010001e00001421ed48000281000e002bb0407cdef7be9
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3815dcd3000f2beb34c003defacd3000e000a05c003def7d66cbda000120c003d25acd3000f495f59807c975493e000faa4b598f9780006aa0000057687b2f68005d263e5e02ea8d8003caf7d66
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99592734) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0xaedefa95f5496805d5ef795ef495cbaa6a92001400140010000), (unpackWindows 5 3 5 0xf93e5f97b40038000), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99592734) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 2075959207
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x621891e00015c48e08000237238200000114e0807bd6b5ae101ee0021bb4000431238201ef8856b840038008db901ee5c42b86ed5800028100000000400077000040800000008a0407bc2b5ae1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf5ae2f2c003811bbcb000f8862f2c00380027173dda000168c003c2b8bcb000f0ad71780039710c5e000f8857178f768005c2e00015ae2478000011b91e01ee02e20d8003d6b5c5e
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69962014) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x11bad710ae310c00b8ad6b0ad710a9710001000140010000), (unpackWindows 4 3 5 0x1ee7bb40038000), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69962014) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 2139847207
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c70c00003000cc00031
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bcf2003bf3200cbc320cc80f2
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c90tll c90tlr
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fc0f3c3fcf3fccccf3303fc33f338c33033830e3c3bf0e3338f33
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 2203847207
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e0038c0e0ccbf3100c80f2f0c403130c73000003000c300f31
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03cf0ff3cff3333ccc0ff0cfcce30cc0ce3c3bf0e3338f33
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 2331847287
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33100c4c31033000c0c303cc0f000c0c3003000003000cc033c0
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3c0cf303cff3003c30f33cc33303cc0ce0cc80f200cc3f3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 2331847327
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc73c00f3330000030000c030c0
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0ce3cc433203c8cf3
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 2331847347
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c43cc00c70c00003000cc033c0
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0ce3cc433203c8cf3
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 2331847387
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cf003cc00c40c00003000cc030c0
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c0ce3cc433203c8333
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 2331847527
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cf003fc00c70c00003000cc003c0
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0ce3cc433203c8cf3
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 2331847547
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403130c4cf1c3f03fc0003000c0f33fc
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3303cccf03383ce0cc80f20fc8cf3
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 2331847587
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cf003fc00c70c00003000cc003c0
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0fccff3303c0ce3cc433203c8cf3
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 2395863207
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc0f0cc80f2033800d0334031000300030c43cd
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 2395895207
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c730000030000c030c0
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0ce0f3433203c8cf3
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 2395903207
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c70c00003000cc033c0
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0ce0f3433203c8cf3
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 2395975207
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331cf0003130c70c00003000cc003c0
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0ce0ff433203c8cf3
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 2523847327
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f3c3c0ce0cc80f233ccc310330031cc00000c000300c300f31
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 2523847527
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c40fc0ff0031c3003c00003000cc033c0
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccc0f3c3c0ce3cc433203c8cf3
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1375047207
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0338f3103c830330c70c000c730000030000300331
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1439047247
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c00c703103030c00003000cc0300c
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c3c40f2c3cbf310cc73313cc40f1
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cccef338303ffc80ce0fcb3f23fcb0ce
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3c3ff0f333c30ffc0cc0ff03f30f
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1439047267
noncomputable def c107tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00cf0030ccc0033030cc0f330300c030303c00000000c00000303c0c0
noncomputable def c107tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc7c331fc0c40331c0cc43031cc0c70031f0c300031300c4f031
noncomputable def c107tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c107tlll c107tllr
noncomputable def c107tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33c70032033c70cf1333c700f1303c7f331cccc4f331003c7c0f1
noncomputable def c107tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c8fcf2333cbccf20f3cb30f2033cbc0f2c03c8c0f20c3cb0cf2
noncomputable def c107tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c107tlrl c107tlrr
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c107tll c107tlr
noncomputable def c107trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ce0c33b00cefcfc800ce3033833f2ccfc8c3f200fcb03f2f0fc8f3f2
noncomputable def c107trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c0303cf338fcceff338cccef33380cce3c33bf0cec33383cce
noncomputable def c107trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c107trll c107trlr
noncomputable def c107trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c3cc30fcc03cf00f00c3cf303fcc0c330330c0fc303ccc0c300f
noncomputable def c107trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccffc33c3ccfcf33c30cfcc33cf30f0cc3f330ffcc3cf0cf
noncomputable def c107trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246543) c107trrl c107trrr
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c107t⟩
theorem c107tlll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlll.values = true := by
  decide +kernel
theorem c107tllr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tllr.values = true := by
  decide +kernel
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c107tlll c107tllr (by decide +kernel) c107tlll_closed c107tllr_closed
theorem c107tlrl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlrl.values = true := by
  decide +kernel
theorem c107tlrr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlrr.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c107tlrl c107tlrr (by decide +kernel) c107tlrl_closed c107tlrr_closed
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trll.values = true := by
  decide +kernel
theorem c107trlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trlr.values = true := by
  decide +kernel
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c107trll c107trlr (by decide +kernel) c107trll_closed c107trlr_closed
theorem c107trrl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trrl.values = true := by
  decide +kernel
theorem c107trrr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trrr.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246543) c107trrl c107trrr (by decide +kernel) c107trrl_closed c107trrr_closed
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1439047287
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c43031cc0c400f1f0030003100000c000300330031
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcb03f230fcbc3f2303cbc0f2f03c400f2c03c803f2
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c0f000300c0f0303c0338c0ce3cfcbf3f20033bc0ce
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c30cfcc33cf0cffcc0c300f0cc0f33033cc0f300f
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1439047367
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c03330c00c40c00003000cc030c0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f130c8f31f0c4331ccc7f31
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030338ccef338ff233cbcf20fcbff2
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333c30ffc0cc0ff03cf0f
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1439047447
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20cfcbc0f1003c4c0f1003c800310c0c4c03c00000c000f00f33031
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cffcc0c300f0c33c03030cc0cc0cefcfc800cef0338f303
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1439047467
noncomputable def c111tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33303c0c0033030cc00030300c000000c000f0000c0c0
noncomputable def c111tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c43031cc0c4f031f0cf00031300f3c03c30cf3c031
noncomputable def c111tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c111tlll c111tllr
noncomputable def c111tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c400f1303c7c0f1cccc4f33130cc7c3310ccc7f331
noncomputable def c111tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf2fc3c80cf20f3cb30f2f33c73032003c8f0f2
noncomputable def c111tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c111tlrl c111tlrr
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c111tll c111tlr
noncomputable def c111trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33800ce3033bc0ceccfc8f3f2ff3c803f20cfcbf3f2
noncomputable def c111trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00f3cce3f33bfcce3333bccce3c33bf0ce033383cce
noncomputable def c111trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c111trll c111trlr
noncomputable def c111trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3ff00f00c3cc30ffcc0c300f0cc0f33033cc0cf00f
noncomputable def c111trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccffc33c3ccf3f33c30cfccc3cf30ffcc3cf0cf
noncomputable def c111trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c111trrl c111trrr
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c111t⟩
theorem c111tlll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlll.values = true := by
  decide +kernel
theorem c111tllr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tllr.values = true := by
  decide +kernel
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c111tlll c111tllr (by decide +kernel) c111tlll_closed c111tllr_closed
theorem c111tlrl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlrl.values = true := by
  decide +kernel
theorem c111tlrr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlrr.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c111tlrl c111tlrr (by decide +kernel) c111tlrl_closed c111tlrr_closed
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trll.values = true := by
  decide +kernel
theorem c111trlr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trlr.values = true := by
  decide +kernel
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c111trll c111trlr (by decide +kernel) c111trll_closed c111trlr_closed
theorem c111trrl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trrl.values = true := by
  decide +kernel
theorem c111trrr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trrr.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c111trrl c111trrr (by decide +kernel) c111trrl_closed c111trrr_closed
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1503047207
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0ce0c0cc31000300000c40f2
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1567047207
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c303030c00f30c40f2000300000c40ce
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1695047207
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c80ce0c0c03130c73000003000c300f31
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1759047207
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c80ce0c0c03130c73000003000c300f31
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1823047207
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c313cc70c00003000cc00031
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303cc0300380ce000c303
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1887047207
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c00303c80ce0c0c03130c73000003000c300f31
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 2015055207
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c333303c0f23cc430d0338c3133000310300000c003300c300331
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 2015071207
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2033833300c4c310003000330030d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 2015095207
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033830d03c833330c4cc000c73000003000c300f31
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 2015103207
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033830d03c833330c4cc000c73000003000c300f31
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 2015111207
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7cc0c300cc000c73003c00c000003000f003f00
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33300ccc333ccc0f20038f0d303430d00c80ce
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 2015119207
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c300cc000c730000030003000f00
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c333303c0ce003430d03c8033
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 2015135207
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2033833300c4c310003000330033d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 2015143207
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccc0f033833d03c83ce33c403130c4cc000030003f00ff1
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 2015151207
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3130c7c310cc70c0330330000030000300031
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f333bcce03c8cf20338333
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 2015175207
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c333303c0f23cc433d0338c3133000310300000c003300c300331
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 2015191207
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f033833d03c833330c4cc000c73000003000c300f31
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 2079047207
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303c0f203383ce30c4cf1000300000c4ff1
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 2143047207
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c433103030c00003000cc00031
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ff33833333c80ce3338c0f
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 2207047207
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c433103030c00003000cc00031
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0ccccf30338ccef338c0f
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 2335047207
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0338f3103c833330c70c000c730000030000300331
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 2399047227
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3300c0c0f03000cc0f000000c00000300003000300c0
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3310c0c4f03100cc40031f3300c00c30c30c031
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0f3c803f20033830f23ccc40cf1003c80cf2
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0cc3cf30f0c33cf00f0f33803330c03c030f
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 2399047267
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a069372af0a34a4dcdbc28d007736f0a2400000000400077000050801dcabc28929370000528
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x106de07800041253820000055e079d49de0dbb9000e002aee5d49800abb9000f7836ee40000045382
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98603649) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xabc120ceea41b784e9ba906de138eea015784e9ba8055e708eea41b79c29ba906de70a6ea015784e
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75277835d7e93736f06d375260029d7e9372af06d3000e0009c5c003de0971701dcabc1b4c07736f06d3
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57607299) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024887978434) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41b702aedbc15785e0d001578240010000), (unpackWindows 7 3 5 0x13750eea3a93a4dc03b80038000), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98603649) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57607299) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024887978434) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 2399047347
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c730c00c70c00003000cc0300c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3c0ce03c40f20fc8333
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
