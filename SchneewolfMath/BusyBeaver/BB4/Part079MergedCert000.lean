import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c136M : Machine 4 := unpackMachine4 2399047467
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25b56e900ee6015ba400024056e900ee66d5ba40cddc00014a3377015b52800000000400077000050801dcadc32933776d5b528
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x766eadab6e4003800adb9766e002b6e4003ab6adb900000008a040006e092813f5c056d5400776d5b5503f5db56d5400772b74db1
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31945241936) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bb2056e178003ee9beba3bb2056ef08eeced5bbc20001ba6ce08000015b81e0000add3724000004538200010494e080006d5b81e
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1faadd1dbdd9b800a76f766eada9dbc003ab7476f000fb825c5c0002b7091f000fb56e1d80002b70483000e0009c5c0772b70667
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025672329310) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34002611641) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6d5b02b6add15b82b6a0015b8240010000), (unpackWindows 6 3 5 0x7e9dd9766e03b80038000), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31945241936) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025672329310) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34002611641) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 2399047547
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3f33fc00c73c0c0f33000003000c30333c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c333303cf0f0fc80ce33c4ff103c83ce
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 2399047567
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f10cc4c31f0c4f31ccf30c0c0f330000030000300031
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333c30f303fc0f3c3cccef3383f233cbcf20338333
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2463047207
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c80ce0ccc03130c73000003000c300f31
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 2527047207
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f0ccc0f203380f330c73c000c73000003000c300f31
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1317447327
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c40f203f8c0c00030000030031
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1317495367
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe303c00d03c803e303003100030003000c31
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1317575367
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c03030c0303330000030003000f00
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00f80fe303c03d30c43313cc40f2
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1317519427
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0d03c80fe30f00310003000f000c31
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1317447527
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf33c030f30c00003000cc003c0
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0fe303cf3100c4c310cc40f2
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1701447587
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3c0cf330000030000c030c0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0fe30c4f3103c80c3
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1765447587
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf30c00003000cc0003c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0fe0cc4f3103c80c3
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 2341447587
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003c30f033cc3003c00003000cc033c0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3c0f230c43313cc40fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 2344679207
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313f0003130c4cc00f033000003000c3033c0
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc3cc3f3cfcf033cccc0f20c34f0d03f80f3
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 2408679207
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f23334c0df037ccd33c4c31f0c40310003000c0c7cf1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f0333ffbffec03fcfe0ffb0fef3c80fe33fb3fe
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1320783267
noncomputable def c151tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4cfccf3f300031f0330c3cc00000c00030333c3cc
noncomputable def c151tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc733f13cfc7f3f130fc7c3f1cc0c403f1c0fc433f1
noncomputable def c151tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c151tlll c151tllr
noncomputable def c151tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4303dcc0f400fdcffc4fff133fc7cff10ffc7fff1
noncomputable def c151tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffdccff4f3fdfcff703fdf03f430fd00ff433fd
noncomputable def c151tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c151tlrl c151tlrr
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c151tll c151tlr
noncomputable def c151trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c800f2c03c8c0f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c151trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fbfff2c00f800fe0ffcb3ff2c3fc8cff2f3fc8fff2
noncomputable def c151trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c151trll c151trlr
noncomputable def c151trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff83ffecfff8fffec3ff8cffef03fb03fe03ffbcffe
noncomputable def c151trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3cf3cfcc03c33cfccf3ff3cf
noncomputable def c151trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c151trrl c151trrr
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c151t⟩
theorem c151tlll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlll.values = true := by
  decide +kernel
theorem c151tllr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tllr.values = true := by
  decide +kernel
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c151tlll c151tllr (by decide +kernel) c151tlll_closed c151tllr_closed
theorem c151tlrl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlrl.values = true := by
  decide +kernel
theorem c151tlrr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlrr.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c151tlrl c151tlrr (by decide +kernel) c151tlrl_closed c151tlrr_closed
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trll.values = true := by
  decide +kernel
theorem c151trlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trlr.values = true := by
  decide +kernel
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c151trll c151trlr (by decide +kernel) c151trll_closed c151trlr_closed
theorem c151trrl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trrl.values = true := by
  decide +kernel
theorem c151trrr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trrr.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c151trrl c151trrr (by decide +kernel) c151trrl_closed c151trrr_closed
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1320783287
noncomputable def c152tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7736ed85c72dcdbb6171d09010d85c72dc04361724b7010d85c94240436171d09000042094240001081cb7000042000000000400077000040892dc0001080077010d85c
noncomputable def c152tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16e5a1b7cb9849686df2e4003a1b7cb95b9600232e61258008cb93b9686df2e40005db7281000e00232e400000022817424dbb617250936ed85c000086dca04ee58008cb9
noncomputable def c152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523082446940) c152tlll c152tllr
noncomputable def c152tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21285db7cc900000436f54ee85db7cc95ba086df32612821b7cc95ba176df3256e80008cc984a00023326125ddb7cb93b9776df2e56e5ddb7cb93ba00023324ee821b7cc9
noncomputable def c152tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a0021b94eea80086e592dcdbb6f55d0936edbd59424dbb6f5400036edbd501dcdbb6f55d09010dbd572dc0436f564b7010dbd594240436f55cb736edbd5
noncomputable def c152tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944924117) c152tlrl c152tlrr
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037794489) c152tll c152tlr
noncomputable def c152trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x119a9e0000dbe6a7800000453825bab76ddb9612addb76e50000db94e0a12aa1b76e5002b76ddb94eeaa1b76e584aa0021b9400aa1b76e55baa86ddb94eeaddb76e5
noncomputable def c152trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b701195c27424046570807701195c27424dbe6aba50936f9aae72dc046570807736f9aae72dcdbe6ab9d090119aae72dc0466aba4b70119aae94240466aba4b736f9aae
noncomputable def c152trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944972974) c152trll c152trlr
noncomputable def c152trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee821b79375ba086de4dd6e80008937000f76ddc5cee8000893784a000224de50936f95c2000e0009c5e4b736f95c201dcdbe5709cb736f95c27424dbe5708003a1b7717
noncomputable def c152trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b9776ddd9e125ddb77675b9686ddd9e125a1b77673b9776ddd9d6e5800876784960021d9e1285db79373ba176de4dd6e85db79373b960021d9cee5a1b7767
noncomputable def c152trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2278515505463) c152trrl c152trrr
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545037710786) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1574776637157) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dd0dbb6ed021a00200010000), (unpackWindows 13 3 5 0x4a12742509416e81dd092dce5b8077424b5b96772c0038000), c152t⟩
theorem c152tlll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlll.values = true := by
  decide +kernel
theorem c152tllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tllr.values = true := by
  decide +kernel
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523082446940) c152tlll c152tllr (by decide +kernel) c152tlll_closed c152tllr_closed
theorem c152tlrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrl.values = true := by
  decide +kernel
theorem c152tlrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrr.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944924117) c152tlrl c152tlrr (by decide +kernel) c152tlrl_closed c152tlrr_closed
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037794489) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trll.values = true := by
  decide +kernel
theorem c152trlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trlr.values = true := by
  decide +kernel
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944972974) c152trll c152trlr (by decide +kernel) c152trll_closed c152trlr_closed
theorem c152trrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrl.values = true := by
  decide +kernel
theorem c152trrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrr.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2278515505463) c152trrl c152trrr (by decide +kernel) c152trrl_closed c152trrr_closed
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545037710786) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1574776637157) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1320783467
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10cfc43031cc0c4f03130ff0cffc00000c000303f00031
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd3c3f400fd303f430fd0c0f7303d03fc43ff1cffc4f03d
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf203fc83ffdcfff4fffd3cff40ffd30ff433fdccff4cffd
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffecfff8300fcc3fb33fe003f8c0fe0c3f80ffe
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1320783487
noncomputable def c154tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x176dca04077010dbad00000008a05d1936ed8dc9464dbb637000021b728194640436370077010d8dc74640436371d1900004200000000040007700004089464000108007736ed8dc
noncomputable def c154tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ca376df324000010dbd58ca286df3263288008cc93ba286df324ee8ddb7cc9000f76df2e40038008cb9000e86df2e5d1936edbad94640436eb407736edbad9464dbb6eb4ee88008cc9
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999576816557) c154tll c154tlr
noncomputable def c154trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdbe6a7807701195c60000db94e0800addb76e500000114e080000119a9e3b9776ddb96325a1b76e5002a86ddb9400a80086e53b960021b9632580086e53b9686ddb96325ddb76e5
noncomputable def c154trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee8ddb79378ca376de4dcee8a1b79373ba200224de32880089378ca286de4dc0038002717000e86ddc5dd1936f95c69464046571807736f95c69464dbe5718003ddb7717
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999576864198) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57596885) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dd0dbb6ed021a00200010000), (unpackWindows 7 3 5 0x128c9d1946513ba203b80038000), c154t⟩
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tll.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlr.values = true := by
  decide +kernel
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999576816557) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trl.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trr.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999576864198) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57596885) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1320799327
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f203f8c0f00c4c3100030000030c3d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1320799527
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f033c00c40c00003000cc030c0
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0f23cc4c3d3cf40fe
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1707847327
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4c0c00030000033c0c
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fcfef00c0fe03c8c3ef0f8cfe
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1707847387
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c7c31f0cbc0c00030003030031
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fcfef0f80fe33fbc03
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1707847587
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf303c30f3c3ccc030c000030000c0003c
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323cc7f31f0c8c313cf3f3c00c7c31
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ccfef3fbc033cfbf3ef3c8c3ef0f80fe
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333fc0f330fcc3303cf0f
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 2347847327
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c830310f0c4ffcc3f330f3cc000c43f0c03030330c30c00000030000cc0033c00f0cc
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ffff30c03ffcf3ffccff0f3fcfcffc33003fbf0330c0f8f3323fcc800f20f0fbf333
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2347847387
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03330c00f03300000300003033c0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83313cc7f3100c4c31cf30fccff33c31
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfef0f8f3ef3cbff230fbf3e
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0fffccc0f3ccff33f3cfc0f
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 2347847587
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcccf00fcc3f03c0cf033000003000c30303c
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83313cc7f3100c4c31cff0ffcfff3c31
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf333fbcfef0ccf3efcf8c3ef3cbff2f0f80fe
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0ff33c3cf303fc0f0fccff3ffccf0f
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 2411903207
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c8f3cd3ff34f0cd0cc343f0d3f3343c31000c4303130c00000030000cc0033c000c0d
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ffff30c03ffcf3ffccff0f3fcfcffc33003fbf0330c0f8f3323fcc800f20f0fbf333
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 2411911207
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbccdf0c80f230c7c31000300000c4ccd
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfef0ccc0ffcf80fef0f833e3cf8cfe
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 2411919207
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f031000c430313c0c4c0c000000c000f0003c0c0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f2fc0c800f23c3cbf0cd3ccc7f3313c334f032
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe003f830fe3c3f8f33e3c0fbf03e0ccfbf33e
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30ffc03c330f3cc3ff0330f3f8fcfeff3f8300f
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 2411991207
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233f7cfdf0c8c31000300000c7c31
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3ffbffef0cfcfef0f80fe33f83fe
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1333447207
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03c83313cc40fe00c43c0cf033000003000c300c31
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1336647227
noncomputable def c168tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7360045e931d470117a4c851c045e9300780117a4c851c0001081cd80000420000000004000780000408751c00010820d80000420
noncomputable def c168tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c288bcdd70f0a000875c6c280021d728ea22f375c736179de9320d85e77a4c751d79de9321475e77a4c01e179de9328ea000875c
noncomputable def c168tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257006459468) c168tlll c168tllr
noncomputable def c168tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3a88bcd6e68ea00085b93c2800216e5b0a00085b900000008a0400022f3281a3a93bcdd70f0a4ef375c6c293bcdd700004ef3281
noncomputable def c168tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a2f3bc1a39a0022f04f068008bc16c1a0022f05b0a4ef35b96c288bcd6e68ea4ef35b93c293bcd6e40038008bc1
noncomputable def c168tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033513153977) c168tlrl c168tlrr
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858146875228) c168tll c168tlr
noncomputable def c168trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x179de678000004538200017994e08000011799ea39b3bcef04f06cef3bc13c1a8bcef05b06a2f3bc1000f3bcef05b06cef3bc1
noncomputable def c168trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x751c042db480785e779b6736179de6da0d85e779b68360045e6d9d475e779b6851c045e6d807801179b67360045e6da1475e779b6
noncomputable def c168trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011924887990) c168trll c168trlr
noncomputable def c168trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe8bce05dcd85e6b6d2836179adb480038002817751d79adb4a1475e6b6d201e0042db49cd8010b6d28360042db480785e6b6d2
noncomputable def c168trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b06cef382f6c1a8bce0be8e6cef382f3c1b3bce0be8e6a2f382fa39a00220bcf06800882f6c1a00220bcf06a2f382f
noncomputable def c168trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022310423) c168trrl c168trrr
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2286802745042) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810690091969) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 13 3 5 0x36143c2947520d839b001e10a39d47360d3c1b47340038000), c168t⟩
theorem c168tlll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlll.values = true := by
  decide +kernel
theorem c168tllr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tllr.values = true := by
  decide +kernel
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257006459468) c168tlll c168tllr (by decide +kernel) c168tlll_closed c168tllr_closed
theorem c168tlrl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlrl.values = true := by
  decide +kernel
theorem c168tlrr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlrr.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033513153977) c168tlrl c168tlrr (by decide +kernel) c168tlrl_closed c168tlrr_closed
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858146875228) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trll.values = true := by
  decide +kernel
theorem c168trlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trlr.values = true := by
  decide +kernel
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011924887990) c168trll c168trlr (by decide +kernel) c168trll_closed c168trlr_closed
theorem c168trrl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trrl.values = true := by
  decide +kernel
theorem c168trrr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trrr.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022310423) c168trrl c168trrr (by decide +kernel) c168trrl_closed c168trrr_closed
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2286802745042) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810690091969) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1400647267
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b75281ef640166d50079015bb5400000008a07bd90002b4400000000402cd4000010001e40001420fd9000ab44
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b2b000068aef642cd5f6400000453820001ba94e0807901517d9000e002b724fd900517d9ef640145f64fd90b357d9
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2570135284897) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bdee6afeca000ea8bfb2807ee6afeca3f7b9abfb28fde8a2fecaecac0001aabb2b0059ab601fa28bfb2bbde8a2feca
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde8b3593fef7a01464fc07e815193f3f7a2cd64fc003ab759173cac002a3ba5668000403000e000a45cfde805193f
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4065991862502) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1424030) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x15b00b2add459a815100a200280010000), (unpackWindows 10 3 5 0x3bde9fbd01fbd95bbd91fb201e52b340038000), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2570135284897) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4065991862502) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1424030) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1528647267
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd4000038200000114e08003800acc901e40545f65074000038201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000403000e000a45c003ab359173cac002a398e83800040300000566a7b72b00006aa000ea8bf729a838000403
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107631490) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 11 3 5 0x3ef72b1f7201e52b36cd420e86a0e741c0038000), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107631490) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1592647267
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19a94e08003800acc901e40545f64000004538201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000403000e000a45c003ab359174210000100da840000403dcac0001aa8003aa2fdca3cac002a39acd40000403
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415838) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 10 3 5 0x7dee563ee403ca566d9a86a1084200038000), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415838) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1720647267
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7901517e100000114e080002bb7281962800229b00000002281000e002bb24079015dc5ca52800229b3f2c0008a340000000040007900005083fe4002b11314a0008a6c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abb791701fe05464ff14d8000403961a000100e94d8000403000e000a45ff2c00006aa000ea8bff2b14a0000da200000576e7a94a0000da296280003688f2c000a8f6
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124670850) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaeabb702a200280010000), (unpackWindows 9 3 5 0xfffcb12c5314a52943fe403c80038000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124670850) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1848647267
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b2b0000ca20001ba94e08000015ba9eef640455f6407901517d93f640455f6400000453820000add4a04079015bb5400000008a04fd9000ab44000000004000790000508ef640022d50003800adc9
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3f7a04564ffbde811593f000eadd645e56c8000403000e000a45c07e815193f3cac002a3bbbdea2afecaecac0022b9807ea2afecaecac0022ad8003aa2feca3f7a8abfb2a5668000403
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4065991853738) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2b6add408a8151001400200010000), (unpackWindows 9 3 5 0x77bd3f7a03f7b2b77b23f6403c80038000), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4065991853738) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 2168647267
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd4800038200000114e08003800acc901e40545f65274800038201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000483000e000a45c003ab359173cac002a398e93800048300000566a7b72b00006aa000ea8bf729a938000483
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107631490) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 11 3 5 0x3ef72b1f7201e52b36cd4a4e96a4e749c0038000), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107631490) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 2232647267
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19a94e08003800acc901e40545f64000004538201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000483000e000a45c003ab359174a52000120da948000483dcac0001aa8003aa2fdca3cac002a39acd48000483
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415838) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 10 3 5 0x7dee563ee403ca566d9a96a5294a40038000), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415838) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 2360647267
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4546800001c0a151a00074f590075002933da4000700029f510000000021404000029f6450145468001d3d6401d400a7da6485468000958d0785400029a4c85468000958700000000002000075000002821151a0002561c45468000958d1445400001a74
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x215110007543f00784029350fd15110007543f0001c0002505d46870000090351a340000240c000729f654171e150074f45a800072933e15251150074f45a9469600001d2600001f6451c08000000a7d91e85468000034a8751a0002937e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2180866) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x29f00074a7d900a4c000a000080000), (unpackWindows 10 3 6 0x786151a4546878545115001d48544515110001c0000), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2180866) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2488647267
noncomputable def c177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800adc9ef640002d9000000022810000add4a07bd90009b540000000040007900005083f64002ad10079015bb54
noncomputable def c177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ba9e00000114e080006ea5382ecac0026a7bbd900197d93f6404d5f67bd901357d93f640065f67b2b0000382
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32482072537) c177tll c177tlr
noncomputable def c177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde832fecaef7a9abfb2807e832feca3f7a0cbfb2807ea6afecaecac0001aabb2b0009ab6000ea8bfb28fdea6afeca
noncomputable def c177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde801993f3f7a04d64ffbde813593f3f7a00664fc003ab75917958e000120e5668000483000e000a45c07e815193f
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042334918894) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4065991855270) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x15b0032add409a8151001400240010000), (unpackWindows 9 3 5 0x77bd3f7a03f7b2b77b23f6403c80038000), c177t⟩
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tll.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tlr.values = true := by
  decide +kernel
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32482072537) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trl.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trr.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042334918894) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4065991855270) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 2552647267
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x356d000038200000114e0807901517e10000aed4a04003800aec9c5b40000e08ff9000ac4401e4057715258b0000d24000000004000790000508b6ac00034900000002281
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfcb00026cdc07f815193f000eaed645f16d0009b1fd5b40026c7eda38000483961a000120c003aa2ffca00000576a7bf2c00006aa3cb0002a3d80038002917
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124408706) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaeabb502a200280010000), (unpackWindows 10 3 5 0x7feadac5b5f962dab4b163fe403c80038000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124408706) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1336647287
noncomputable def c179tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d937ce0f18b6011383c6418044e0f1906000042000000000400076000040862d80001080076011383c
noncomputable def c179tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x831600226c4ec580089b15b1600226c40003e6f281641937ce0f00000002281000089bca0400380089b1
noncomputable def c179tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698204432444) c179tlll c179tllr
noncomputable def c179tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b2089be6c60c5a26f9b13b2089be6c4ec5a26f9b15b2000226c60c800089b1000e89be6c56c5a26f9b1
noncomputable def c179tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114e096c83e6f9b18320f9be6c60c5be6f9b1000ef9be6c4ec5be6f9b15b16f9be6c4ec83e6f9b1
noncomputable def c179tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252746455473) c179tlrl c179tlrr
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015759800753) c179tll c179tlr
noncomputable def c179trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x641937cdeb80764df37ae62d937cdeb98b601137ae0000044de780004df379e01d8044deb990601137ae
noncomputable def c179trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef9bd85c0038002617000e89bd85d8b64df35c262d8044d70990601135c201d937cd7099064df35c2
noncomputable def c179trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31676511682) c179trll c179trlr
noncomputable def c179trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x831689bd93cec5a26f64f5b1689bd93d6c8000864f5b16002193e0c5800864f3b20002193e0c8000864f
noncomputable def c179trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8320f9bd93cec83e6f64f5b20f9bd93d6c5be6f64f5b2089bd93e0c8226f64f3b16f9bd93e0c5be6f64f
noncomputable def c179trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015795873359) c179trrl c179trrr
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088711247) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81679234) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x137cc089be6f44de00200010000), (unpackWindows 11 3 5 0x106416c81d906418c5b0076418b5b16762c0038000), c179t⟩
theorem c179tlll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlll.values = true := by
  decide +kernel
theorem c179tllr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tllr.values = true := by
  decide +kernel
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698204432444) c179tlll c179tllr (by decide +kernel) c179tlll_closed c179tllr_closed
theorem c179tlrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrl.values = true := by
  decide +kernel
theorem c179tlrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrr.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252746455473) c179tlrl c179tlrr (by decide +kernel) c179tlrl_closed c179tlrr_closed
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015759800753) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trll.values = true := by
  decide +kernel
theorem c179trlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trlr.values = true := by
  decide +kernel
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31676511682) c179trll c179trlr (by decide +kernel) c179trll_closed c179trlr_closed
theorem c179trrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrl.values = true := by
  decide +kernel
theorem c179trrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrr.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015795873359) c179trrl c179trrr (by decide +kernel) c179trrl_closed c179trrr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088711247) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81679234) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1336647347
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc730cc3333ccc3033c00003000cc0300c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c3f23cc43f103c80fe
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1720647367
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf130c4f31cf30f0cc33003130333c0c0333000003000c30330c
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303fcc3ff0cf0ff00c03e03f80f230c8f320fcbf03
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1912647367
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf310fc4031c3333cc30c73c0c0333000003000c30330c
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfff0cc0f3c3fc03fc0c3f23cc80f203fbcc3
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 2360647367
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf130c4f313f30ccccf30031cc333c0c0333000003000c3030cc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303fcf3ffccf0ff0cc33e03f80f230c8f320fcbf33
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 2552647367
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c4c310fc70cc0003000c0333cc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccc0f333fc3303c83f203fbcf3
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1400647387
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c730cc3333ccc3033c00003000cc0300c
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf03f8c030fc40f20fc8f03
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1528647387
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303133f3000310c0c4c0cc00000c00030030c3cc
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2300c800f2303c83ff10cfc733f103fc73ff1
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333030c00f30030cc0c0ffe33fc800fe303f8cffe
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcfc0c300fcc03c33cf
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c187M : Machine 4 := unpackMachine4 1592647387
noncomputable def c187tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30a6011783cc558045e0f31565df383c01d977ce0f30a65df383c01d8045e0f00764df383cc29937ce0f30a60000420000000004000760000408c55800010831564df383c
noncomputable def c187tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e14f9be7855853e6f9e1562a0022ec6b8a8008bb1000ef9be7855850008bb1ae140022ec40038008bb10000f9bca0400022ef2813e140022ec4f8a8008bb1
noncomputable def c187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c187tlll c187tllr
noncomputable def c187tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114e080004de53823e2a8bbe78558aa2ef9e1ae2a8bbe784f8522ef9e156148bbe786b8abe6f9e13e2af9be78558abe6f9e1000e8bbe786b8522ef9e1
noncomputable def c187tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc2b0045eaab15c0117aaac2b177ceaab15c5df3aaa01f0045eaab0ac4df3aaac57137ceaa8000011779e000137cde780005df379e01f137ceaa807c5df3aaa
noncomputable def c187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98456450) c187tlrl c187tlrr
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2990704884193) c187tll c187tlr
noncomputable def c187trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3be70c333e14f9c30cc003be6f617c570045df580038002617000e8bbd85f15c5df37d601f0045df5807c5df37d6c2b137cdf5b15c4df37d6c2b177cdf5b0ac01177d6
noncomputable def c187trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae2a8bc30cc07c4df3543ae148bc30ccf8aa2f0c33562a8bc30cc003a2f0c333e148bc30cd58abe70c33ae14f9c30ccf8abe70c33ae2af9c30cd58522f0c33
noncomputable def c187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478876400691) c187trll c187trlr
noncomputable def c187trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e2af9bd93d58abe6f64f3e14f9bd93d5853e6f64fae14f9bd93c07c0117543c2b0045d50f0ac5df3543c57137cd50c07c5df3543c57177cd50f15c0117543
noncomputable def c187trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x562a002197eb8a800865f5614002197eb85000865f3e2a002197d58aa2ef64fae2a8bbd93eb8522ef64f3e148bbd93d58522ef64f3e2a8bbd93cf85000865f
noncomputable def c187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2992181278287) c187trrl c187trrr
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3344787518787) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33367734230) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x22f77ce6f9a2ef7cde00200010000), (unpackWindows 11 3 5 0x18ae30ac00f8ae2aac54f8ad70a56147c280038000), c187t⟩
theorem c187tlll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlll.values = true := by
  decide +kernel
theorem c187tllr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tllr.values = true := by
  decide +kernel
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c187tlll c187tllr (by decide +kernel) c187tlll_closed c187tllr_closed
theorem c187tlrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrl.values = true := by
  decide +kernel
theorem c187tlrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrr.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98456450) c187tlrl c187tlrr (by decide +kernel) c187tlrl_closed c187tlrr_closed
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2990704884193) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trll.values = true := by
  decide +kernel
theorem c187trlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trlr.values = true := by
  decide +kernel
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478876400691) c187trll c187trlr (by decide +kernel) c187trll_closed c187trlr_closed
theorem c187trrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrl.values = true := by
  decide +kernel
theorem c187trrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrr.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2992181278287) c187trrl c187trrr (by decide +kernel) c187trrl_closed c187trrr_closed
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3344787518787) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33367734230) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1720647387
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31cc330cccf333c000333000003000c30300c
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf03303cf0f03f80030fc40f20fc8c03
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1848647387
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3333cc00c73c0c0333000003000c30330c
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf03303cf0f00f80fe0fc40f20fc8c03
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1912647387
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31cc330cccf330c0cf003000003000cc0300c
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c00f303cf0f03f8c030fc40f20fc8f03
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 2360647387
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c70cccc300cccf330c0cf033000003000030300c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3cccc0f3c3c0fe30cc0f23cc43f10fc8333
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 2488647387
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c730cc3333ccc3033c00003000cc0300c
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf03f8c330fc40f20fc8f33
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 2552647387
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f31cf3330cc330031c0333c000333000003000c30030c
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033cc333ccc0fe03c83f200cc0f3
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1336711447
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc303f0ccfc30ff0c30000000c00033000cf00
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0340ff1cc0343cf10c0c43c310c3c403f1
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f800f203fcb33cdcfc3730cdcf3373fcd
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3c0f0cf3c03fe30cf8cf3e003f8300f
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1336799447
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400023772813c9c0022b10079011bcdc93aa0000a04fd9000bcb4ef64002f2d0fd90005cb4000000004000790000408ef6400172d3b270000ac4
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf2c80088ed00000114e08fd9016ddb9ef6405b76e40038008dc93f6402b76e7bd900addb993aa0001687b2c80008ad01e402b76e4079016ddb9
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4066394507413) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xec9c0015b58f27000b6d63f7ab6efb2bbdeadbbeca3c9c0015b5bbde95bbeca000eb6efb2807e95bbeca0000046ee7800395bbeca3f7a56efb2807eadbbeca
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfde816d96fef7a05b65bcfde80ad96fef7a02b65bc07e816d96fef640045d9c0790111767000e000a45c003a3779173f640045d9c07e80ad96f
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4064918157014) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116282242) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x11b46ee05b4056800b001000140010000), (unpackWindows 10 3 5 0x3bde9fbd01fbdec8fd900f2ec9c79380038000), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4066394507413) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4064918157014) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116282242) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1336663467
noncomputable def c196tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4cffcf3ff00031f03f0c3fc00000c000303f3c3fc
noncomputable def c196tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc4c3f1cc0c403f1c0fc7c3f1
noncomputable def c196tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c196tlll c196tllr
noncomputable def c196tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x337fff100037000d0ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c196tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcdf0f340fcdc3f3703cd30337c0cd00f34c3cd
noncomputable def c196tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c196tlrl c196tlrr
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c196tll c196tlr
noncomputable def c196trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc8c0f2f03c80ff2fff3400f20ff373fcd3ff3700f2
noncomputable def c196trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fecc0f800fec03f8fff2f3fc83ff2cffcbfff2
noncomputable def c196trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c196trll c196trlr
noncomputable def c196trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff83ffecfff8fffec3ff8cffecc3fb33fe03ffbcffe
noncomputable def c196trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3cf3cfcc03c33cfccf3ff3cf
noncomputable def c196trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c196trrl c196trrr
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c196t⟩
theorem c196tlll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlll.values = true := by
  decide +kernel
theorem c196tllr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tllr.values = true := by
  decide +kernel
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c196tlll c196tllr (by decide +kernel) c196tlll_closed c196tllr_closed
theorem c196tlrl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlrl.values = true := by
  decide +kernel
theorem c196tlrr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlrr.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c196tlrl c196tlrr (by decide +kernel) c196tlrl_closed c196tlrr_closed
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trll.values = true := by
  decide +kernel
theorem c196trlr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trlr.values = true := by
  decide +kernel
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c196trll c196trlr (by decide +kernel) c196trll_closed c196trlr_closed
theorem c196trrl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trrl.values = true := by
  decide +kernel
theorem c196trrr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trrr.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c196trrl c196trrr (by decide +kernel) c196trrl_closed c196trrr_closed
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1336679467
noncomputable def c197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x776679acc745d99e6b31cab0119acc745c0466b32d170119accb2ac0466b31cab0000420b2ac0001081d170000420000000004000770000408b45c00010800770119acc
noncomputable def c197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ba28ccf2e62e8a333cb98ba200232e55688008cb9000e8ccf2e40004f33281000e00232e4000000228172ad99e6b32cab6679acc00008ccca04ee88008cb9
noncomputable def c197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098657921740) c197tlll c197tllr
noncomputable def c197tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x745d99b5556d17666d55572ac0435556cab010d55501dd99b5554077010d555745c04355562e8cf33cb9000f3ccf2e4ee8cf33cb955a33ccf2e6d17010d555
noncomputable def c197tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114e0800066653823b953ccf3662e54f33cd955953ccf364ee52333cd98b948ccf3662e50008cd9b2ad99b5554ee50008cd9559400233655652333cd9
noncomputable def c197tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970155214165) c197tlrl c197tlrr
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471197428921) c197tll c197tlr
noncomputable def c197trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb2ad99e62a807701199c6745d99e62aad1766798aa72ad99e62a9cab01198aab2ac04662a9d1701198aa000199e667807701198aab45c04662a807766798aa
noncomputable def c197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55aa0021b98eeaa3336e6b2ad99e6718eea80086e68baa0021b99d1766799c6b45d99e671acab01199c6b45c0466719cab01199c601dd99e6719cab66799c6
noncomputable def c197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999039994310) c197trll c197trlr
noncomputable def c197trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b948ccecde2e52333b373b940022cde2e50008b3755940022cdc0038002717000e8ccdc5e2eacf336e655aa8ccdb98eeacf336e655ab3ccdb98003cf33717
noncomputable def c197trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ba33ccdd9d568cf337678ba28ccdd9d568a3337673ba33ccdd9e2e8800876755a20021d9d5654f33b373b953ccecde2e54f33b373ba20021d9cee8a333767
noncomputable def c197trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470257904439) c197trrl c197trrr
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2399447234278) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153438) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e408ccf33466600200010000), (unpackWindows 13 3 5 0x595672acab462e89dd1b45ce8b80772aca8b9477280038000), c197t⟩
theorem c197tlll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlll.values = true := by
  decide +kernel
theorem c197tllr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tllr.values = true := by
  decide +kernel
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098657921740) c197tlll c197tllr (by decide +kernel) c197tlll_closed c197tllr_closed
theorem c197tlrl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlrl.values = true := by
  decide +kernel
theorem c197tlrr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlrr.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970155214165) c197tlrl c197tlrr (by decide +kernel) c197tlrl_closed c197tlrr_closed
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471197428921) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trll.values = true := by
  decide +kernel
theorem c197trlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trlr.values = true := by
  decide +kernel
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999039994310) c197trll c197trlr (by decide +kernel) c197trll_closed c197trlr_closed
theorem c197trrl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trrl.values = true := by
  decide +kernel
theorem c197trrr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trrr.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470257904439) c197trrl c197trrr (by decide +kernel) c197trrl_closed c197trrr_closed
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2399447234278) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153438) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 1336695467
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc400310c0c43c3130c00330000000c00033000c0fc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf003f8300f0f03f303e3033400f203fcb3c3e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1336703467
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd0c0c4333100fc4ccfc00000c000303f00031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c0cfe0c03f333e003c80ff2cc0f800fe
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1336743467
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc433f1cc0c4f031fc0c4cffc000c4c0fc00000c00030ff03031
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f403fd0c3f730fd3c3f4f03dfc0f73ff103fc43ff1cc0f4c0fd
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f800feffff400f203fc8cffdcfff4f3fd0cff733fdfcff4fffd
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffecfff8300ffc3fb33fe0c3fb30fe3c3f80ffe
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1336751467
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0cf3f303e003c80ff2003f8303100fc4c0fc00000c000000c4c0fd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1336759467
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x233328100011ccca040776639accb2ed98e6b100770119acc00000008a05cbb0119ac4b2ec0466b11cbb0000420000000004000770000408b2ec0001081cbb6639ac4
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b968cc7365765a331cd9b2ed98b5754ee58008cd95d960023366cbb010d5d501dd98b5754077010d5d5000e8cc72e4003c731cb972ec0435755cbb662d5d5
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939560121) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeea80086e65daa0021b99cbb66398aeb2ec04662b807766398aeb2ed98e62b8000663999e01dc04662b800066653825d971cc7364000004538200000466679cbb01198ae
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b971cc6cdd765c731b375d960022cdcee5a331b375d968cc6cdc003a333717000f1ccdc5d76ac7316e65daa8cc5b98eeac7316e6000e0009c5cee58008b37
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025057691366) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023753264345) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x663902331ccd199c731466200200010000), (unpackWindows 7 3 5 0x165d9cbb00ee5d96772c0038000), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939560121) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025057691366) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023753264345) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1336775467
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f10ccc43f310c0c4ccfc000c403310cf00ccc030f00c0c000000c00003300c0fc
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c33cf0c03c00fe033f8330fcccf80ff2cc0f800f2303f4ccfd033cb3f3e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1336783467
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc4c0fd00fc433f103fc4cffc000c4c0fc00000c00030ff03031
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf03ffb3ffe0c03c00fecc3f80ff233ff400f2cc0fb33fe
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1336647487
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x226f28101d8044e2f00764d738bc00000008a0591601138ac000000004000760000408645800010819164d738ac
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b22b9ae6c62c8a26b9b1000eb9ae6c4003a26b9b1000e00226c4ec880089b18b2200226c4ec8a26b9b1
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48689793) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x645935cd71991601135c601d935cd7180004d7379e00000114e080004de53820000044de7807601135c6
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b22b9ad93e2c8a26b64f3b22b9ad93e2c8800864f000e89bd85c003ae6f6173b22002193cec8a26b64f
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533847) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390332193201) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d730226b9bd137ae6b44d600200010000), (unpackWindows 6 3 5 0x22c89d91645803b00038000), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48689793) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533847) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390332193201) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1336671527
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70fccff0fc00003000330303c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3f20fc430d03c80fe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1336751527
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcff0303cc3f3cc000030003300fc0
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7f3d0ff433d30c7c310fc4f3d
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbff203f83f203c8cf2f3c8ff2
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffe303cccf
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1336647547
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c403130c70fc0003000c0f33fc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0fe3fc40f20fc83fe
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1336719567
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfd500086ec002c8dd6120077011bcd401dd546f353bd52375420000000004000770000408ef5400010800772375440
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe8dd65d4003eea8db90001bac3764fdeeea8da900000008a0400023752813f7a00236a40038008db9
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088084936428) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fa046ebd807ed50deaa000e8de7ae8000551ba9e0001ba94e08000561b3820000046ea7807e810deaa
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfbac1dbc07e811b56701fb546d59cfde8008537000e0009c5c003a3757170001bacac7cfdeeea8537
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34046327542) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaa36046d1baeeb0dd5000200010000), (unpackWindows 4 3 5 0x3f7a03f40038000), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088084936428) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34046327542) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1336799567
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1faa000086ec003aa0011bcd4000ee0011bcd4ef7aa000004200000000000100000ee000004083f7aa0000042000016023758cc
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4538200007023759f50001d023759f5077bd00008da90000000002281000000237528101fbd00008da90000700008db9
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 131572028180204) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3bd0011baf60000046eb1eda000fd0011baf60001d02379eaa000000011ba9e000fd0010deaa003bd0010deaa0000702379eba
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x46eb3b77000fd0011b567003bd0011b567077bd0000853700007023757170000046eb3b1f01fbd000085370001d02375547
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064781079) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1189761922) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x11b02375000080000200000), (unpackWindows 7 4 5 0x77bd01fbd003bd000fd0001d0000700000), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 131572028180204) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 3) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 3) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064781079) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 3) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1189761922) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1400647587
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333ccc30fc80fe3f0c3f100c4c31c3f0000c00303ccff00f2
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1528647587
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff103c8c3133c43f1c3f33fc0003000c0f0031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cfc3303cccf0ffb3fec0f80fec3f8cc3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1592647587
noncomputable def c213tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x4a6cf9d65209b3e7594826979d6528c00016584a6979d652c9a5e75944a60088d1072b99553475800058e28c0000e2000000008007280008081ca21154d1d60001658
noncomputable def c213tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x49d016cd8607405b361007979952400253450100700844a401f3e654900000214068a96cefe47765b3bf928ab996fe48260168f32c9805a3cc776e65bf90001134501
noncomputable def c213tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 191583122836) c213tlll c213tllr
noncomputable def c213tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x4a800e7f060a0039fc181dcf996c6c765e65b149dcf996c6c773e65b149d97996c60a33e5b81b28cf96e06ca25e5b814a89796e060a25e5b814a8cf96e060765e65b1
noncomputable def c213tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x28816cf97676c5b3e5d9db39979761d2e65e5da8839979761d25b3e5d8000d14702000211347aca0059fc14a80167f060a0059fc10000851c08003994d1e
noncomputable def c213tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 191663153089) c213tlrl c213tlrr
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 190925091681) c213tll c213tlr
noncomputable def c213trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x795548ac74884665700794d285c01c008a1700744d285c01d15522ba2059f7689db0e7dda21d259f7688748e7dda2a20e5b7689db396dda2a2039f7689db167dda2
noncomputable def c213trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x4a8008c23e0a005b08f81d01661fec7403987f49d01661fec7405987f49d00e61fe0773e766fb1dcf9d9bec765e766f49d979d9be0765e766f49dcf9d9be07403987f
noncomputable def c213trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31333115479) c213trll c213trlr
noncomputable def c213trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xa20e659afddb39966bf828cef82aeca25be0ab4a8cef82aeca33be0ab4a896f82ae8839d689b76ce75a26ddb168e89b1d2223a26e88168e89b1d2e75a26e0a25be0ab
noncomputable def c213trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x20773becdbb1dcefb36ec765becdb49d96fb36e0765becdb49dcefb36d2a33e6ad7828cf9ab5e0a25e6ad776c5b39afd2a25e6ad7b28979ab5eca33e6ad7
noncomputable def c213trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 173970089663) c213trrl c213trrr
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 191663288463) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31332949410) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0xcf99795b3e6501621100e94d44d008002000), (unpackWindows 11 2 6 0x76cb288284a8a20b1d81d49d1d2007000), c213t⟩
theorem c213tlll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlll.values = true := by
  decide +kernel
theorem c213tllr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tllr.values = true := by
  decide +kernel
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 191583122836) c213tlll c213tllr (by decide +kernel) c213tlll_closed c213tllr_closed
theorem c213tlrl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlrl.values = true := by
  decide +kernel
theorem c213tlrr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlrr.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 191663153089) c213tlrl c213tlrr (by decide +kernel) c213tlrl_closed c213tlrr_closed
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 190925091681) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trll.values = true := by
  decide +kernel
theorem c213trlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trlr.values = true := by
  decide +kernel
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31333115479) c213trll c213trlr (by decide +kernel) c213trll_closed c213trlr_closed
theorem c213trrl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trrl.values = true := by
  decide +kernel
theorem c213trrr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trrr.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 173970089663) c213trrl c213trrr (by decide +kernel) c213trrl_closed c213trrr_closed
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 191663288463) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31332949410) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1720647587
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff00310cf333cc3f30c0cf003000003000cc0303c
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3f0cc0f3c3c0fe030c0f23cc43f10fc8cc3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1848647587
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3f33fc00c73c0c0f33000003000c30333c
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0f0cf80fe0fc40f20fc8cc3
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1912647587
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c70fcc0f333ccff30c00f03300000300003033c0
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf303c30f3c3c0fe330c0f23cc43f10fc8fc3
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 2040647587
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f3f33fcfff3c3c0003000c0f30fc
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccc0f333c0fe0fc40f20fc8cf3
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 2360647587
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c43fcccf30fccff03c0cf033000003000c30303c
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3fccc0f3c3c0fe33cc0f23cc43f10fc83f3
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 2488647587
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc403130c70fc0003000c0f33fc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ccf30fc80fe0ff8ff3
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 2552647587
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73fc00c4c3103f30fc0003000c0f03fc
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cccf0f3c3f30fc80fe33ccff3
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1339847247
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c803f2cc0c400f2303c80031c00c4c00c00000c000f00303031
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c300fcc03c30cf003f8c0feccfc8f3f2fcfcbc0fe
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1467847267
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70cc0003000c0333cc
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf200c80f2c3cbcf2
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c222tll c222tlr
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f300cc0f333cffe0ffb3fe33f803e03fb0fef3fbffe
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 2107847267
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70cc0003000c0333cc
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf200c80f2c3cbcf2
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c223tll c223tlr
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cffe0ffb3fe33f803e03fb0fef3fbffe
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1467847287
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3303cccf3300c000300000300cc
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230c7c3103c8cf2
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf303fc0f033fccf
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1723847287
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3303cccf3300c000300000300cc
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230c7c3103c8cf2
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf303fc0f033fccf
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 2107847287
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3303cccf3300c000300000300cc
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230c7c3103c8cf2
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf303fc0f033fccf
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 2363847287
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3330cc0c3000cc03330c0f000c0c3003000003000cc033c0
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f23cc7f31c3cbc310cc7031cf3003130c7331
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330cccffe0ffb3fefffb0fe33fbff2cfc8ff203fbcfe
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3c30f3c3cc0f0fcc00ff03ff0f
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1723847387
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c0030fc80fe300c03130c400c0003000c0300f2
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2363847387
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c033003103030c00003000cc0300c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cccc0f3c3c0fe3cc40f20fc8c33
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1339847447
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c0c73031003cbc03c00000c000300f00031
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c03c30cf3c33cc0fe3cfcbf3f2003fbc0fe
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1467847467
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70fc0003000c0f33fc
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf230c80f2c3cbcf2
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c231tll c231tlr
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff00cc0f333cffe0ffb3fe33f8c3e03fb0fef3fbffe
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 2107847467
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70fc0003000c0f33fc
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf230c80f2c3cbcf2
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c232tll c232tlr
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333cffe0ffb3fe33f8c3e03fb0fef3fbffe
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1467847487
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8cf203cb0f2f3c8c3100c7031c3f0000c00303ccff3c31
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 2107847487
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8cf203cb0f2f3c8c3100c7031c3f0000c00303ccff3c31
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1339871527
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf03c83f203f803130c4cc00003000c0f030d
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1339951527
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c8f3dfcf7c3100c4c310cf70fcff0303cf300000c000cc03f033fc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffff8c0f333c3fe33fbcfeffcbcf20fc8ff203f8ffe
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1723847587
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c0f033cccf330000030000c030c0
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf330cc0f3c3c0fe3cc40f20fc80c3
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 2363847587
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0031ccf30fc0ff03c0cf033000003000c30303c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3fccc0f3c3c0fe33cc0f20cc4f310fc83f3
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1407047327
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83c300c70c003303000003000cc00c31
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1407047527
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33c003f30c00003000cc003c0
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303c0f230c43313cc40fe
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1471063207
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f203f83c330c400d000300000c40cd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1471079207
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe0f0c00f30c40cd000300000c40f2
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1471095207
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f80cd03c83c330c70c000c43000003000cc00f31
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1471103207
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f80cd03c83c30cc403130c73000003000c300f31
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1471159207
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80fe0f0cc31000300000c40fd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1471175207
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303c0f23cc40fd0ff40fe
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1471199207
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80fe0f0cc31000300000c40fd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1535047207
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe0f0cc31000300000c40f2
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1599047247
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0f0cc0f00c4c31000300000300f2
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1599047327
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0f0cc0f00c4c31000300000300f2
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1599047447
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0f0cc0f00c4c31000300000f00f2
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1599047527
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf00c00003000cc030c0
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0fe0cc4f3103c83c3
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1727047207
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83c300c70c0cf003000003000cc00c31
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1791047207
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83c330c73c000c73000003000c300331
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1855047207
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c4c313cc70c00003000cc033c0
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303ccc30cf80fe030c3c3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1919047207
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0f0cc0f000c0f203f830330c73c000c73000003000c300f31
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c257M : Machine 4 := unpackMachine4 2047047287
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe33cbcf203c8c31f0c70f200c4cccf3300cc0003000c333031
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cc0ff03f3cf003cff3ffcc3f333fbcfecfcf00f
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 2047047327
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83f300c430c33333000003000c300c31
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2047047367
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313c30ccc00c70c00003000cc00c0c
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c0fe03c803e0cf80f3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 2047047387
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c0fe3cc40f20fccc3133300310300000c003300c300331
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 2047047487
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c8c31f0c70f200c4cfcf3f00fc0003000c3f3031
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf303fc0fcf3f3f33fcfcfec3f8cfe0fcfff3
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 2047047527
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccf00cfc0ff30c00003000cc003c0
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c0f230c43313cc40fe
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 2111063207
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33400f2f003430cd3c3343031cc0c4003100000c000c00c4c00d
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03f33f33cfcff3f3f03f803f3f03c800fe303f833f3
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 2111103207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8ccd03c83f33cc403130c73000003000c30030d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 2111111207
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d30c4f3130370c00003000cc00031
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c0fe03c803e0cf80f3
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2111119207
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c0fe33340f20fcc33100c4c310300000c003300c300f31
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2111191207
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303c0f203f83fe30c4cfd000300000c4ffd
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 2175047327
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f3c3ccfe03c80fe0fccc310330031cc00000c000300c300f31
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2175047527
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c40fc0ff0031c3003c00003000cc033c0
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fccc0f3c3ccfe3cc40f203f8ffe
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 2239047247
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c800fecc0c400f2303c80031c00c4c00c00000c000f00303031
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c300fcc03c30cfccfccf3f3f03f803f30cfcff3f3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 2239047447
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe0c0c73031003cbc03c00000c000300f00031
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c03c30cf3c33cf3f3f03f803f30cfcff3f3
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 2367047207
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f03c83313cc40fe00c43c0cf033000003000c300c31
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 2431047227
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf4d5e3dc5c7d34057717312d5e3dc5cc4b4057717358947b7d44d3e91edf510f4d015dc5cd624aedf5135890000528d3e800014a007a2bb7d240000000040007a000050801e91edf4934fa2bb7d44
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25a7f6f1ed1a69e002bb44003f6f1ed1000e002bb465ac76f16c9a6b1dbc5b265a7800aed196b00029b2400000022810001dba4a065ac76f197496b0002a5d29ac000a974a6b1dbc65d29ac000a6c9
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2151072128092) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf4d5e2d7e27d340535f8b12d5e2d7e2c4b40535f88f4d5e3dbbe7d3578f6ef8f4d014d7e27d340576efb12d015dbbe3d340576ef8000015db9e00000114e080005d25382000178f6e7b12d5e3dbbe
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e91ede3af4fa47b78ebd3e8aede3af5892bb78eb01e8aede3af58947b78eb969fdbc68de5a7800aa37a69e002a8dc0038002a170000aedd20c00047b7483000fdba685e9a7f6f1a37
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2151072061410) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862586207953) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e3d02bb1edd5dbf6f10015dba40010000), (unpackWindows 12 3 5 0x7d347a6b12d535896b1a7d007a6b12a69f2d3c0038000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2151072128092) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2151072061410) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862586207953) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 2431047267
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff2c00f83ff10cfc40ff1003c8cfcc000c4c0cc00000c00030f303031
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf03fcccff30c03cc0f300fcc0ffec03fb03fec3ff8c3f3
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 2431047287
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114e080005525382c7640025f8658b000d7c1000e002b727bd900097e100000008a071d90000c34962c002a1b3bd90000c2400000000400079000050801e4add70900006ea9281
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x258e800d93f3cb0056ed5f1de800993f000fbaa645f16800006abef7a00264ffb2c00004830000add520fbde812feca963a04bfb2b1de812feca3cb006bfb680038002917
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1424030) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2b6add4006800add5200240010000), (unpackWindows 10 3 5 0x3bdee3bd963a796258b77b2c76403c80038000), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1424030) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 2431047347
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc730cc3333ccc3033c00003000cc0300c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0fc80fe3cc43f103c83f3
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 2431047547
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c3133c70fc0003000c0f33fc
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3fe03c83f203f83f3
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 2431047567
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20fc4c31f0c40f2cff30fc0ff303c000300003f0031
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccff03cccf0f3fcfe0fcc0fe3fcbff233f8c0f
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2559047207
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe0fccc31000300000c40f2
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 3909447327
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c00ce300c800f23033800310c0c4000c00000c000c00333031
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 3909447527
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3331cc0c40331000c4033cc0cf03031000f00cc03330000c000000c00030303003c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03ccccecc00f300f30338ccf200338c0f2300c800f2033c80cce
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 3912695207
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c00ce300c800f23033b303100034003100000c0000c0c7000d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 3912775207
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d000f7003d0ccc7303100cc73331000c40cc03330000c000000c000303003031
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03ccccecc00f300f30338ccf200338c0f2300c800f2033c80cce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 3912783207
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c0c4c31000300000c7c31
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83fdcff7032c0f40fd3fc7ff100f70fd
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33b00e033b0cecfc8ff233cbcf20fcbff2
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf300cc0fcf38fceff3bc0f
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 3925463207
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114e08077000068a00242cd17a4117669a95d745d9a6a5762e90b345e93b9a000b284000000228100019a6a4740038b34d3800000000401cd400001008bae2cd34e2ee68002ca1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22e88b3472f8bae0009d9c00380027173b9a000100eee6800040300222cd1cbdd17668b8ca045c0166f48000668b8ca01dc01668d9d770059a36045d9a2e329d170059bd2
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024808646282) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb22cd00010000), (unpackWindows 11 3 5 0x1175e2e8801175dce8b811700eebb9a77340038000), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024808646282) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 3925479207
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a04000669a91d04980166d416e88b34d388ba22cd34e1d260059b5000222cd34e16e58b34d388b962cd34e00038b34d3800000000401cb400001003b962cd34e0ee88b34d38
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77669a94572dd9a6a5162e90b36cb13ba42cdb2c56e90b36cb100019a6a514117669a92d745d9a6a4b4077669a92d5b96000b2862e58002ca172dd9a6a4b40090b36cb1
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023678622881) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11766d98ca745d9b6632807766d98ca745c01668b800066d98ca72dd9b663280770059a2e72dc01668b8077000058a745d9a6a514000004538272dc00016281170059a2e
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16e90b3466b8ba42cd19ac0090b3466b5ba22cd9d9e2e88b367673ba42cd19ae2e5800276700222cd9d9d6e58000403745c0165768ee58000403000e0009c5cee88b36767
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74893858266) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75001080133) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x59166c2cd00010000), (unpackWindows 17 3 5 0x45d25ba4774800945d15ba27744008ba2e045ce5b807745cb5b96772c0038000), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023678622881) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74893858266) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75001080133) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 3925495207
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e9891d3b9a000ae85cd82af456000000008a040006242281000e2bd30e0003aaf4c3800000000401cd4000010000014c48401cd80af4560
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b7a6212cee68000403000e0009c5c003e24271701dd4c49a280770057a3600000114e08000484538201dc0001a280775157a36
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024046181313) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f4c515700aeabd057a5312bd1589080010000), (unpackWindows 4 3 5 0x1dc77340038000), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024046181313) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 3925503207
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee58002ca13ba22cdb2c4000000228100014d48a04000669a91d000f6cd34e1d160059b5000000000401cb40000100000e2cd34e1d1666d9b50
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee88b3466b3ba36cd19acee58000403000e0009c5c003d35271701dc01668b807766d9a4600000114e080006a4538201dc0001628077669a8ca
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024579562673) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x334d66d900b36cd859b5b3416694d480010000), (unpackWindows 5 3 5 0x1dd101dc772c0038000), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024579562673) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 3925519207
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14d43284ee58b36cb100000008a04000669a91d3b96000b284004669a84872d80166d400038b34d3800000000401cb40000100000f6cd34e1cb666d9b50
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b962cd19acee5db3466b00014d4900c0038002717000f4d41d9c07766d9a2e01dd9a69708077000058a00000114e080006a1938201dc01668b8ee58000403
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023774256305) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x334d66d900b36cd859b5b3416694d400010000), (unpackWindows 4 3 5 0x1dc772c0038000), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023774256305) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 3925535207
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3800271701dc015e8d8ee6800040300000114e080005e8a8c500017a2a334077000068a00017a626740098af456000000008a040088af452800000000401cd40000100000e2bd30e0ee68002ba1
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bd00010000), (unpackWindows 4 3 5 0x1dc77340038000), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 3925583207
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1595a2740003ad128100012b44a0400059d689d000f2b3acc00038ab2b30000000004018b40000100000eeb3acc00000002281
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf2b4585cec58000403000e000985c003bad161701d801564b807659d674600000114e080005a2538201d800016280765656746
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088687777) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b2b59d600aa2aca568bad1959ceb380010000), (unpackWindows 4 3 5 0x1d8762c0038000), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088687777) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 3928647207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c83331cccc4c0320c0c7303100000c000000c40331
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce333c800ce3033b3003
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 3931847247
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31c0c4c31f0c700ccc333000003000c300031
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23ccbf3203cbc320ccb03203c403230cb332
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecc38f0efc38c0ef03800e0fcb3f2c03830e
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3cccf303fc0f3c3ff03330fc03f338c033c0fcc3
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 3931847447
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3332ccccb3031300c80332f00f0003100000c000300f03031
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c30c33c30ff0c33033bc0cefccc800f20033b3003
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3935047207
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f20ccc7303100cc73331000c40cc03330000c000000c000303003031
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3303ccc0f300fcc00c0cce3333800ce033c8ccf2303380303
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 3944783207
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fb03e03fb0fecfc8ff233cbcf20fcbff2
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf300cc0fcff8ffefffbc0f
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 3957455207
noncomputable def c297tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffe0d00b77e603fe0d0004fe60ffe0d0004fe603fe0d00b77e600000700b77e4000000000001003c1a8000001006e1a80000010001e0d0004fe60
noncomputable def c297tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1e0d00002da100000000022810000016efca1d3fe1400b775703fe140004f570ffe140004f5700001400b77570ffe1400b77570
noncomputable def c297tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33071248504176) c297tlll c297tllr
noncomputable def c297tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf0009ea9d13fff016efca35ffff016efca35ffff0009fca35000f0009fca3501ff0009fca353fff0009fca3501ff016efca35
noncomputable def c297tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xddd53382ffff016eea9d1000000004538201ff016eea9d13fff0009ea9d1ffff0009ea9d10000016eea9d13fff016eea9d1
noncomputable def c297tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35115663010257) c297tlrl c297tlrr
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2312328787799457) c297tll c297tlr
noncomputable def c297trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf00005bbb63fff000b776aaffff000b776aaffff00004f6aafc1b80000068a01ff00004f6aa3fff00004f6aa000f000b776aa
noncomputable def c297trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3ffffddd53fc2000ffddd53fc201fffddd53fc23ffff13d53fc20000713d53fc2000ff13d53fc201fff13d53fc2fffff13d53fc2
noncomputable def c297trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4435120669178806) c297trll c297trlr
noncomputable def c297trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xff009ea84f3fe0d00002c3fffe0d00002c3f8370d000004033c1b8000027eefc1b8000027ee01e0d000004030000700002817
noncomputable def c297trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xffe0d0005bc5ffffff16eea84f01e0d0005bc5f01fff16eea84f3ffff009ea84ffffff009ea84f0000716eea84f3ffff16eea84f
noncomputable def c297trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35180087519311) c297trrl c297trrr
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4503599054143426) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1030792152714) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x5b00b770004f16eea009ea0000200000), (unpackWindows 15 4 5 0xfffff3ffff01fff000fffc1b8ffff03fff001ff0000f08370dffe0d3fe0d01e0d0000700000), c297t⟩
theorem c297tlll_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlll.values = true := by
  decide +kernel
theorem c297tllr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tllr.values = true := by
  decide +kernel
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33071248504176) c297tlll c297tllr (by decide +kernel) c297tlll_closed c297tllr_closed
theorem c297tlrl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlrl.values = true := by
  decide +kernel
theorem c297tlrr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlrr.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35115663010257) c297tlrl c297tlrr (by decide +kernel) c297tlrl_closed c297tlrr_closed
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2312328787799457) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trll_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trll.values = true := by
  decide +kernel
theorem c297trlr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trlr.values = true := by
  decide +kernel
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4435120669178806) c297trll c297trlr (by decide +kernel) c297trll_closed c297trlr_closed
theorem c297trrl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trrl.values = true := by
  decide +kernel
theorem c297trrr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trrr.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35180087519311) c297trrl c297trrr (by decide +kernel) c297trrl_closed c297trrr_closed
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4503599054143426) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 3) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1030792152714) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 3957463207
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30310cf0333c0000c730c000000c0000c30003c0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c34030d30c3403f103cc400f1c03c703f1
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f80ff233fc803f2300c800f2033c8c3f2
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f30cf0cf3c3f0f303fb30030c03c30cf
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 3957471207
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84162bcf142105804dc5004162bcf1400038af3c3800000000401cb40000100a2d00000400105804dc50
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x42179e20b610809b882d002179e20b400809b882d000179e2074ee58002ba15d16000ae8410809b882d
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8420013578a0ba00026de0420013578807700579ae00000114e08077000058a82e8000162a0ba00579ae
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8416015e93e1058002a370416015e93d745800040304202bcd78a1080af35e23b96000100c0038002717
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158966242) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269989275693) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5715e601340010000), (unpackWindows 11 3 5 0x105d21080210002003b9745c20b0416772c0038000), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158966242) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269989275693) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 3957495207
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5eb891d3b9a000ae85cd82af556000000008a040006242281000e2bd70e0003aaf5c3800000000401cd4000010000015c48401cd80af5560
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b7ae212cee68000403000e0009c5c003e24271701dd5c49a280770057ab600000114e08000484538201dc0001a280775557ab6
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024046312385) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5c555700aeabd457ad712bd5589080010000), (unpackWindows 4 3 5 0x1dc77340038000), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024046312385) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 3957535207
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf73031000c4303103cc403c00cf0030c000000c000cc30333c0
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f30cf303fb30030c03cc3f2300f800f233cf4c032033c800fe
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 3957543207
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0333c003f003fc0cc30003c000000c0000c30033c0
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf733f10ffc73ff10c3c730f10c0c7303103cc433f1
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f8cff2300f800fe003c80cf203cf4cf3d300c8c3f2
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0fc3f30cfccf3f300330ff80ffe33ff8300f
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 3957551207
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x310c0c4f3c00cf0333c0fcf00f0c0fc30030c000000c000cc30003c0
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3dcfcf4cf3dfccf40f3df3cf4333dcccf4c33d03cc4033df0cf4f33d
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f23cfc8c3f2fc3c80cf20cfc830f2cc3cbc032ffcf4c032003c8f0f2
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c3f0f3c03ff00fcc33fc0fecc00c00fe300fbc03e303f8300f
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 3957575207
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c00f3033cc000f0330c000000c0000c3000cc0
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d00cf4c33d03cf40331000c43031cc0c40f31
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe300f8c33e33cf8ccf2003c8c0f2033c8c3f2
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf0fc3f3f0fcc33c330fcc00c300fcc03f330f
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 3957583207
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0000c40fc00cf0333c00ff003cc0cf30030c000000c000cc30003c0
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f203cf4cf3d300cb3cf100cf40cf1cc0c40f310f3c4c33d
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fe33ff8ccfe003f8c0fe00ff8c03e30cf8c3f2333c803f233fc8cf3e
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcc33c3ccfcf33c3f0fcfc3c330f0c03f300fccc3c30cf
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 3957591207
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b96000b2857658002ca1ec162cd7560000000228100019aea674f05804dd58ec160137562cb4000010000000000401cb40000100000e2cd74e0f058b35d58
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ec0166ab8003b753ec201dc000162a0bb000058a01dc0166abbbd866ba9ad00000114e0807866ba9ad3f6026ea6b7bd809ba9ad3f619aea6b40005753382
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32222456237) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f602cd57abbd80b355ea3f6001357abbd8004d5ea01e02cd57a8fded753ec2ef7b5d4fb08003d753ec23f7add4fb0bbdeb753ec201fb5d4fb0a0bb00026e6
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c160166d5fb058059b5701fb9aea13cfdee6ba84fef7b9aea13cfde89ba84fef7a26ea13fb058002b375d96000100c003800271701fa26ea13c003e6ba84f
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023678612483) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34015100610) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae84dd0059166a01340010000), (unpackWindows 14 3 5 0x3bde9fbd01fb05dbbd81fb001e003b9765f60b3c16772c0038000), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32222456237) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023678612483) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34015100610) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 3960647207
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc433f1ccfc40ff10c0c7303100000c000000c403f1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffecc00c300f303f8c3fe003c80ff2003f80ffe
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 3963847207
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f3cb0f233c83f2c0c8c31f0c40310003000c0c40f2
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 4226247227
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f031c0cb00c000000c00c40f2
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 4229447287
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c31f0c7032c03003100030000033031
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003300cc0fc338cce33cbcf2033bcce
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 4235847287
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f0c4032c0c8031c0c400c0003000c030c31
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcce000cc03033b0cef3c800ec038cce
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 4239047287
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f0c4032c0c8031c0c400c0003000c030c31
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc03003f00f333bccef3c80cec338003
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 4245447287
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c31300c8303130c300031030c4c30030030cc0000000c00000c00cc0c
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f00c3c0c0f3303cc30f3003c300c00ce30cc800f2c000f3c03
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 4248647287
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f20ccc73331300c83031cc0c4c00c00000c000000c40331
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30030c03f300f03338ccce333c800ce3033b0003
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 4251847287
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc320f0c4c0320c0c4c30c000c40c3133030c30030030cc0000000c00000c00030c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fcc30c300fc030f33030030c30c3cf00f3003c300c00ce30cc800f2c000f0303
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 4255047287
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c8303130c3000310f0c4c300300300c0000000c00033000cc0c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f00c3c0c0f3303cc30f0c03cf00f0003003c800cecc00c0303
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 4271047287
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c31f0c7032c03003100030000033031
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003300cc0fc3f8cfe33cbcf203fbcfe
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 4280647287
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032003c833f103fc43ff1000c4303100000c0003003003f1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f30030c03c33cf03ff8cffe003f8c0fe30ffb0003
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c319M : Machine 4 := unpackMachine4 4283847287
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c703130c700c00030000030031
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c319tll c319tlr
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f300cc0f333fffecff8ffef3f80fec3f8cfe0ff8003
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 4287047287
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8cc32030c400310c0c43c3133030cf0030030cc0000000c00003c00cf0c
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f03c3cfc0c03c3ccf0f0c03cf00f0003003c800fecc00f0f03
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 4226255327
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 4226263327
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 4226271327
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f300c800f20c00c003100034000c000003000300300032
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 4226279327
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00f20000f3003000c4000d00000300030030c032
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 4226295327
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 4226303327
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 4226311327
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f300c800f20c00c003100034000c000003000300300032
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 4226319327
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00f20000f3003000c4000d00000300030030c032
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 4226335327
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030003d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 4226351327
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0030c03c00f2300c83032cc00c300c000c4000c00000300030030003d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 4226359327
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03cc032003c8300330030003100000300000030003d
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 4226375327
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x331000f4c00c0f3033cc0000c430c0cc3033000000003000003000cc0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc00c300fcc03cc0f2033c8c03200cf4c33d003c8ccf2
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 4226391327
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030003d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 4226399327
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4c30c000c40c3100c00c00c0000030000f000cc0c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c00c3cc30c300fcc00f3c03330c8c332003cb3303
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 4229447347
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c7c31c0c8031000000cc033031
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff338c03303f0ce33cbcf20338cce
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 4235847347
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc3100cb03200c7031000000cc030c31
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcce300cc0f033b0cef3c800ec038cce
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 4239047347
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc3100cb03200c7031000000cc030c31
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f333bccef3c80cec338c03
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 4245447347
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c83031030c43c3133030c30c000000300300300031
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccc0f30c30c03f300330cc800f20033b3c03
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 4248647347
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c83331cccc4c0320c0c7303100000c00c000c40331
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce333c800ce3033b3003
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 4251847347
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c83031030c43c3100c30c30c00000c00c330300031
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c30c3cc30c300fcc00f3c0330cc800f20033b3303
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 4255047347
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c830310f0c4c03233030c30c000000c00300300031
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccc0f30c30c03f3c03003c800cecc00c0303
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 4271047347
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c7c31c0c8031000000cc033031
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f8c03303f0fe33cbcf203f8cfe
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 4280647347
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c80ff10ffc4c0320c0c403f100000c00c000c433f1
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3c0ffe003f8c0fe30ff8cffe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 4283847347
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcf2c3c8cf20fcb03230c7c3100c4000003300cc0c40f2
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 4287047347
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c83031030c43c3133030cf0c000000f00300300031
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c03c3ccf0c300fcc00f3c0333cc800f2003fb3f03
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 4239047367
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c300f000380003cc00cc0320c0c8300c00000c00c000c400f2
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 4245447367
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b3003000c4c03200000c00c0c0303032
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 4248647367
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b3003000c4c03200000c00c0c0303032
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 4255047367
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c300f000380003cc00cc0320c0c8300c00000c00c000c400f2
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 4280647367
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf200fc8c03203fc43ff10c0c800f10c3c4300c00000c00c000c433f1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c300fcc00cf0030c33cc3fe03ff8c0fe000f8c03e00ff8cffe
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 4287047367
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc320f0c8c032000c40c310c0c8cc0c0f030c00c0000003000c030c30c
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cc0c00c3cc30f3c033f00f3003003c8003e3c00f3303
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 4226247387
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00030c00f3003000c4c03200000000c3003000f2
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 4226255427
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb00dc0c400dc0f0000300003c00c7032
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 4226295427
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03cc00d300c800f2300f00031000003000cc000000d
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 4226319427
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00c300f0000cc032003c8300300034c03c000c73000000003000000f0c00d
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 4226375427
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331300f73cc0300f00031cc3000cc00000330000c3003cc0
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30030c03f300f303c80cf230cf4c032003c8ccf2
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 4226391427
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb03dc0c403dc0f0000300003c00c7032
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 4226399427
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f40031030c4033c300f0cc3c30cf03cc00c30330c000c000000cc0033c00ccc033cc0
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3cc30c03c0cc30c30f30c30f30f3c03003cb3003330c8033d30cf4c03230ccb3303
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 4248647447
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cb3331300c800f2cc0c4033100000c03c000c43331
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3cccce333c8c0ce0333b3003
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 4255047447
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c4cf3c000c73031030f0cc3c000000c00300f0c33c
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc32ccfc73ff1300cb30f1cccc43f31cfcc73cf1
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccfcecc00f3c0303338ccce33cc800f230338c3ce
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccf0f3fc30c03f30c3ccc0c3f03cfc0f3cc3
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4280647447
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf203fc43ff1300cb303100000c03c000c433f1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c300f0cf3ccffe303f8c3fe03ffb3003
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 4287047447
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c83ff1cffc433f1cf0c73f31ccfc7303133cf00031330f0000003c00c03c03cf00c31
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3fc30c03c0fc30cf0f33c30ff0f3c0333ffb3003333f8cf32003c8c0fe03ffb3f03
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 4226255527
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b0b0115568835c0022b9000b01155683c2c04555a3b068115d38000000004000780008ab43c1a04574e00038115d40
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4538201e08aaa764fd822aa9d9ef608aaa767bd822bab3500008aeac7407822bab353f608aeacd400022aa9d9
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bded553ec2000f554fb0807ed553ec23f7b554fb08fd801156aa01e00001a2a0d70000ca201e00455aabbd801156aa
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec1a0021d5fbdea2aa84f3c1a0021d5c07ea2aa84f6bb2000100c0038002817000e8aaa13cfdea2aa84f
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032536982531) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89469826) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x115455400200010000), (unpackWindows 11 3 5 0x1def4fde80fdef607ec007841aeec1a78340038000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032536982531) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89469826) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 4226271527
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c00310000030c0300f0030d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 4226279527
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d300c8c33c000c40c310f300c03c0000003000c300cc3c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f30c30330f3cc3cf00f330330cc800f2cc00c00c3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 4226295527
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c33c000c4030d0f300c03c000000c000c300cc3c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c0330cc800f2cc00f3303
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 4226303527
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80031030c4030d300f0cc3c0000030c00f300c33c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c0330cc800f2cc00f3303
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 4226319527
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c8003100c34c032300f0cc3c0000030c00f300c33c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c03003cb30030300f3303
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 4226335527
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c00310000030c0300f0033d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 4226351527
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf4003100cf4333dfc300c03c0000030c03c303c03c
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30030c03cf00f0c3c8f0f2300cbc032003cbf0f2
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 4226359527
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf4003100cf0c33c00cc43cc0cf30330c00000030c003300c03c
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03f30030c30c0cf2003c8c0f2333cb30c3
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 4226375527
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf4c03c000c40331033003cc00000030c0cc3033cc0
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f033c8ccf2300c800f2303cb3003
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 4226391527
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20b60000ba200013c54e08077000058adee089e2ab40782278aad3ee089e2ab4000004538200000008a040038113c3882d80022770f058113c300000000040007700089acdc16044f0c00002278a9d
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bda27885701f689e215cfbda278857dc16002193c00380027173c16002193c003a2788573b96000100cfb801135e2dee0044d78b7bdcf15dc201f73c57708fbdcf15dc201e0044d7896cb8000403
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022451138) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2278022600200010000), (unpackWindows 12 3 5 0xdef67dec07def703ee003c0077416cdc16782c0038000), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022451138) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 4226399527
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d300c8c33c000c40c310f300c03c0000003000c300cc3c
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c0cc3cf30c300fcf00f330330cc800f2cc00f30c3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 4229447547
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc000003cc0f30fc
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23fc7ff1c0c83f1c3c4cf1f3c73f1
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ceffcb00ec33b3f233cbcf20fc8ff2
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3f3bfce300fc0f
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 4235847547
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c80f200cb032c3c8cf103c70f100c400000f303cc0c7cf1
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300cfceff38c0f0f380cec33800e3fcbff2c03b3ce
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 4239047547
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1c0f0031000300000f3031
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf20fcb3f203cb0f2f3c4032c0c8cf2
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff383cecf38fcec338cce003b00e033bcce
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f300c00fc03fc0f
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 4245447547
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80c310c3c43cf1330f0cf3c000000f00300f00031
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfc0f33c30c03f300333cc800f200f3b3c03
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 4248647547
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc40f3100cc43c31cf0c433310c0c4cf3c000c4cc3c00000c03c30cf33031
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf2333c800f230cc8cf32303cb3cf1300cb30f1cfcc430f10f3c4cc32
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c03ccc0cc3ce3333803cecc00c00ce30338c30e30038cc0e33c380cce
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cfcf33c3f0f0cc3f330fcfc3f300f0f03f33c3cc30f3cc30c03f3c0f
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 4255047547
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c830f10f3c4c032330f0cf3c000000c00300f00031
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfc0f33c30c03f3c03003c803cecc00c0f03
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 4271047547
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203cbcf1c0cb0f2c3c703103c703c000003c00c4cf1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffff8c03f03c3fecffbff2cfc8ff2c0f8ffe
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 4280647547
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf203fc43ff1300c830f100000c03c000c433f1
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3c0ffe303f803fe30ff8cffe
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 4283847547
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbcf1c0cb0f2c3c703103c703c000003c00c4cf1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecffb03e3fcbff2c3fbffe
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 4287047547
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c80c310c3c43cf1330f0cf3c000000f00300f00031
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c0fc3cff0c300fcf00f3f03003c803fecc00f33c3
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 4226247567
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f031c0cb03c000003c00c40f2
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 4226247587
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc80031030c4c032330f0033c000000300300f0c33c
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c3cc3cf30c300f0c30f30c3cc00f3c03ccc0c0cc3
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 4290255207
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f00dc0cb031000003100340f2
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 4290279207
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000ccf2f3c8c0303cb00dc0cb031000003100370f2
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 4290295207
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c000d000003000000c4c00d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 4309503207
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c00d33034c30d0c0c40c31000000300000c43c31
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccc0f30c30c03f300330cc800f20033b3c03
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 4341503207
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc310f0c400310c0c7303100f0033c00000030c0cc30333c0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8cf0d300c8cc3200c34c30d03cc4c00d330340f0d
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00c00fe303fb300330fc8c03e003c8c0f2033c8cc3e
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f3c0f0cc3c3f0f0c03f300fcfc0f30c3ccf0c3c0f
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 4293511207
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b30030c034c032000000031300343032
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 4309511207
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b30030c034c032000000031300343032
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 4341511207
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d03034000d30034300dcc30000310000000c00c3000331
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c83032cc0c80c3230c3400320f0373c0d00c34c032
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030f00cc03e0c00f3003303c80cf2cf0c8c332003c8003e
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f300f0f03f3c0f3cc0f30c33f00c3303ccc0c300f
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 4290319207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00030c00f300330034c0320000000310003400f2
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 4309543207
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc40c31cf0c433310fc0000310000003000cc033031
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d300f40c3d330f733f1cfcc730f1cf3c73ff1
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f380cce33338c3ce33cc800f2300c8cc3230cc8c0ce
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccf0f3fc30c03f30c3cf00f3303cfc0f3cc3
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 4341543207
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d0ffc73ff1300f433f103cc430f1cc3c733f1
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fe30fc8cff2300f800f203cf4cf3d300c80cf2
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0fc3f30cfccf3f300330ff80ffe33ff8300f
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 4290375207
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf4003100cc4c03d033003cc00000030c0cc3033cc0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f033c8ccf2300c800f2303cb3003
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 4309583207
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c03d330f4cf3d030c430f1000000f00000c43cf1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfc0f33c30c03f300333cc800f200f3b3c03
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 4341583207
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f3103f003fc0cff033cc00cf0330c00000030c00f30333c0
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f203cf4cf3d300c8c03d00cf43cf1cc3c40cf1cf3c4c33d
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8cffe303f8ccfe00ff8c03e30cf8c3f2333c803f233fc8cf3e
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcc33c3ccfcf33c3f0fcfc3c330f0c03f300fccc3c30cf
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 4290391207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f03dc0cb031000003100f40f2
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 4290399207
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c8c032003c8c0f2300f4033d00000003100cc4c33d
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f0330c3cc3cc00c30c3cc30f3cc3
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 4357447207
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f00ef3c800e300c0f2c3cb0310000031c0c8cf2
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 4373455207
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 4373463207
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 4373471207
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f00038c00e0c00c0032300c800310000030000003400f2
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 4373479207
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c000300038c00e0c00c0032300c800310000030000003400f2
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 4373495207
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 4373503207
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 4373511207
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f00038c00e0c00c0032300c800310000030000003400f2
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 4373519207
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c000300038c00e0c00c0032300c800310000030000003400f2
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 4373535207
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c003d000003000000c4c032
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 4373543207
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c80c310f0c4003d00c0000310000030000f0003031
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3c03ccc0f30c330c3800ce003c8c00e3303b3003
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 4373559207
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03c000e300383003000f4c032000003000000c400f2
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 4373575207
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d300f400310f3033cc000cc430c0cc3033000000003000003000cc0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc00c300fcc03c0cf2333c800f230cf4c032303c8c00e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 4373583207
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf00fc8c00ecc00c003d300c80031000003000003c400f2
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 4373591207
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c003d000003000000c4c032
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 4373599207
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc332003c8c032330c803320f000003100000300003000003d
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03c00c30c30f30c3cc00f3c0333038030e30c3b3303
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 4376647207
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2033cb3331300c800f2cc0c403310000000310c0c43331
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce3003800ce3033b3003
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 4389455207
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303c03e33cbcf2c0f80f2c037032c0c4000300003100370f2
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 4389495207
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03cc032003c8c03e000c4000d000003000cc000c00d
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 4389575207
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d00cf73cc0000c40331cc3000cc00000330000c3003cc0
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30030c03f300f033c8ccf2300c800f2303c8c03e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 4389591207
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303c03e33cbcf2c0f80f2c0f7032c0c4000300003100f70f2
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 4389599207
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf703100f703d3303cc00000c003c00031
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbf3203cb0f20ccb3323cf7f3dc0c8f32
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc033c0c0c3ccf8f3e00fb03e0cfbf3e
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf0ff30cc0ff03ff0f
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 4405455207
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ba91d3ba404555a3ae9011556800000008a07ae68115d58000000004000038115d383b9a04575600090115568
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77000068aef5c8aaa324000004538200015544e0807722aa8c93f5c8aea4d7bd722ba93500008aaa324fd722aa8c9
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31980235061) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cdb0008ae601fb5547ae8fded551ebaef7b5547ae80770008ab601dc0455aa8fd701156aaef5c0455aa8003d551eba
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb9a0022d5fbdea2aa7473b9a0022d5c07ea2aa7476db2000100c0038002717000e8aa9d1cfdea2aa747
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947047939) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982932716706) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x115455400200010000), (unpackWindows 11 3 5 0x1def4fde80fd736ddeb8fd700eeeb9a77340038000), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31980235061) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947047939) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982932716706) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 4405463207
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf00fc8c03ecc00c030d300c800310000030c0003c400f2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 4405471207
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c03ecc00c030d0000030c0000c4c032
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 4405479207
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c800f2303c8033230c34c03230cc80331cf30000310330000000c30330c00f300030d
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3f300f0cc3f3cc3c330c3cc30c03f30c3c030c30c3cc00cc03e00cf8c33e0030c0cc3
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c429M : Machine 4 := unpackMachine4 4405495207
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8c3320f3000031000000c000c300030d
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c03330f8c33ecc00f3303
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 4405503207
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8c332000c40c310000030c00f300030d
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c03330f8c33ecc00f3303
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 4405519207
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30dcf300003100cc730c00000000c00c3003cc0
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8c332000c8c032330c800f2
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00c0c030f00c3003300f8cc3e30cfb3003
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3c0f0cc3f300fcc30f3cc30c03c3c0f
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 4405535207
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c03ecc00c033d0000030c0000c4c032
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 4405543207
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf73ff100cf733f10c3c730f10cfc43ff1
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe33fc8c03e303f80cf233cf4c032003c8c3f2
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c300f03ff8cffecc00c3f0f
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 4405551207
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8333d3ccf7f33dfc30000310000030c03c300033d
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30030c03cf00ffc3c8c03e003c830f23c3cbc03e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 4405559207
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2303c8c33d00cc4033d300c83cc0cf30330c00000030c0033000031
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03f30030c30c033e333c8c03e30cfb30c3
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 4405575207
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf4003100cc4033d033003cc00000030c0cc3033cc0
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f333c8c03e003c8c0f2033cb3003
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 4405583207
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0c03c30cf30cf803f2300fb3003300c80cf100cf43cc00000030c0000c400f2
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 4405591207
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3cf11dba72e80002e8807600089ae00013c44e0b7b722788ad00000114e08076000058a01dc89e22b40000002281000089e2274ee58113c50000000004000038113c30db96044f140fb722788ad
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36e58008a4fdef689e1d1cee58008a4f01f689e1d1c0038002617000e89e1d1cfbda2787473b16000100cfb701135e2dedc044d789cba00089de3ef73c476eb7bdcf11dba01dc044d78974b8000403
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33771560378) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2278022600200010000), (unpackWindows 12 3 5 0xdef67dec07db974dedc7db807700ecdb96772c0038000), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33771560378) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 4405599207
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2300c8033d30cf40332000c43cc0cf30330c00000030c0033000331
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03f30030c30c033e333c8c03e30cf80cc3
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 4408647207
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff20ffc4c032003c833f10000000310c3c40ff1
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3c0ffe303f803fe30ff8cffe
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 4568655207
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc034c0320ccc733310c0343031cc0c4f00000000c000000c40331
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc0cc300fcc03cc0ce03338ccf2303c80cf200338ccce
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 4575055207
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc00c300f0c00330000c000000c0003c000c0c0
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d0ccc733310c03730313f30000310c0c40331
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce033c8ccf20033800f20cc37330d300c8c0f2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c33333333b303300ccf3333
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 4597455207
noncomputable def c443tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffe0d0014fe600000702a77e4001e0d0014fe603fe0d0014fe603c1ba0000050800000000001003c1a9000001006e1a9000001006e1ba00000508
noncomputable def c443tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x54efca1d3fe1402a77570ffe1402a775700000000002281ffe140014f570ffe0d02a77e6001e140014f5703fe140014f5700001402a77570
noncomputable def c443tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1123756762693216) c443tlll c443tllr
noncomputable def c443tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf0029ea9d101ff054efca353fff054efca35ffff054efca353fff0029fca358370d00002d25000f0029fca3501ff0029fca35ffff0029fca35
noncomputable def c443tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8370d0000a9e9ffff054eea9d101e0d0000a9e901ff054eea9d13fff0029ea9d1ffff0029ea9d10000054eea9d13fff054eea9d1
noncomputable def c443tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35115696564689) c443tlrl c443tlrr
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33041183419685) c443tll c443tlr
noncomputable def c443trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffff002a776aaffff00014f6aa000f002a776aa3fff002a776aa01ff00014f6aa000009dd53382000f00000068afc1b8000006aa3fff00014f6aa
noncomputable def c443trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1fff9dd53fc2fffff53d53fc2000ff9dd53fc201fff53d53fc2fc1b800153bb60000753d53fc2000ff53d53fc23ffff53d53fc2
noncomputable def c443trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1030793542582) c443trll c443trlr
noncomputable def c443trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xff029ea84f00007000028173fe0d0000ac3fffe0d0000ac3f01e0d00000483fffff9dd53fc23c1b80000a7cefc1b80000a7ce8370d00000483
noncomputable def c443trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xffe0d00153c5ffffff54eea84f01e0d00153c5f01fff54eea84f3ffff029ea84ffffff029ea84f0000754eea84f3ffff54eea84f
noncomputable def c443trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35180121073743) c443trrl c443trrr
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1125898259873730) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 283522) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2a77001530014f54eea029ea0000a0000200000), (unpackWindows 15 4 5 0xfffff3ffff01fff000fffc1b8ffff03fff001ff0000f08370dffe0d3fe0d01e0d0000700000), c443t⟩
theorem c443tlll_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlll.values = true := by
  decide +kernel
theorem c443tllr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tllr.values = true := by
  decide +kernel
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1123756762693216) c443tlll c443tllr (by decide +kernel) c443tlll_closed c443tllr_closed
theorem c443tlrl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlrl.values = true := by
  decide +kernel
theorem c443tlrr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlrr.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35115696564689) c443tlrl c443tlrr (by decide +kernel) c443tlrl_closed c443tlrr_closed
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33041183419685) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trll_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trll.values = true := by
  decide +kernel
theorem c443trlr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trlr.values = true := by
  decide +kernel
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1030793542582) c443trll c443trlr (by decide +kernel) c443trll_closed c443trlr_closed
theorem c443trrl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trrl.values = true := by
  decide +kernel
theorem c443trrr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trrr.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35180121073743) c443trrl c443trrr (by decide +kernel) c443trrl_closed c443trrr_closed
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1125898259873730) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 3) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 283522) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 4600655207
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff10c0340ff10cfc733f10ffc43031cc0c4f00000000c000000c403f1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf33ffb30330c03cc0fe30ff80ff2300c800f2003f80ffe
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 4603855207
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c40310003000f003031
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2c0c80f2c3cbcf2
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c445tll c445tlr
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cffe0ffb3fe33fb03e03fb0fef3fbffe
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 4546295227
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc0340031300c7c03100030c00c0000300003c003c00c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30330c03cf00fcc3c8f0f2f00c800f20c3cbf0f2
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 4546295247
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df030031c0c700c0003c000030c0c
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 4546295267
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df030031c0c700c0003c000030c0c
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f200cb03203c8cf2
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 4546295327
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f003cb3033cc034c00d0c034c032000c4000c3003330000000030003c000000d
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 4546295387
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c0cf3033003cb300d300c8003300034c00c000c4f00000000300000030300d
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 4546295427
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f003cb3033cc034c00d0c034c032000c4003c300f330000000030003c000000d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 4546295467
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034031c0c4c0dc0f0c3c0003c0000f3c3c
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc33f0ccc0fc3c8cf230cbc3203cbcf2
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 4546295487
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0f0031c0c703c0003c0000f0c3c
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc33303ccf2c0c80f2c3cbcf2
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 4546295527
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x228100018a08a04003aad3c3873622b4d581cd8aad356001dc015a6d00774d569b400000000401cd4800010000013c504000038ad3c38
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b69e234cee68000483000e0009c5c003e28271700014114e08077000068a3b9a000ac94ee6da6ab4500000114e080774f1468a
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94865949) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d3c4d5600ad3c515698ad3b4d58a080010000), (unpackWindows 4 3 5 0x1dc77340038000), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94865949) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 4546295567
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000c4300dcc034c03c00000f000000f3c03c
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00fcc0cc300f3c03cf0f2003c830f2cc3cbf0f2
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 4568703207
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d300c8c00dcccc4000d0c037303100cc4003100000f0000c0c43331
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc0cc300fcc03cc0ce03338ccf2303c80cf200338ccce
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 4597503207
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe2b436e4003b710db93b96000ac94077005682d01dd06e20b4ee5e20dc5000000008a04000437310000000000401cb480001003b9768371400006e62281
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b97686e93cee5e21ba4f3b96000120c0038002717000fb989c5c000621b99e72e82b41bb8077437358a00013114e08077000058a0001686e679cba37106ee
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc437686e0dc005686e6dc40568620db41bb9880010000), (unpackWindows 4 3 5 0x1dc772c0038000), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 4600703207
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd300343ff1ccfc40ff1cffc7303100fc4003100000f0000c0c433f1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3f303303ff8cffe0c03c00fe303f800f2cc034c03203fc8c3fe
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 4603903207
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc037c3100370310003c0000c4c31
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f2f03703203c8cf2
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0feffcb03e03f8cfe
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c33303cccf
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 4549511207
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c032003c8300dcc034c032000c4c0310000300003c003c031
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30330c03cf00f00038c00ecc3c8f0f2fc3cbc00e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 4565511207
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cdc8a108687372a8421a1cdceaca868737201421a1cdcd950868000e2d5b8e0003c356e3800000000401cd480001000000ad58401cdc8002868
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee6d950d653b9a2843594ee68002d25000fab2b534ee68050d6500000008a040006ac228101e62d595c0079ab5657001e70d595c00006adca1d
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983404640360) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77005ab3601dc286acd80772b5668a01dd0d59a28000595ab1e00016e50e08077000068a3b9b0843594000004538200016114e080770b5668a
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b086b36cee6d95acdb3b9a286b36cee6aa1acdb000fab09c5c003eadc9d301dd086acd8ee68000483000e0009c5cee6805acdb
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31987968822) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023991156069) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x356e421a5434286acad005a86acad585ab421054202842ca80050d595ab080010000), (unpackWindows 4 3 5 0x1dc77340038000), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983404640360) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31987968822) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023991156069) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 4568711207
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2303cb300dcccc4300d300cb303100cc4003100000f0000c0c43331
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc0cc300fcc03cc0ce03338c00e333c8000e00338ccce
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 4600711207
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc034c032cffc40ff10ffc4300d0cfc430f1cc3c4003100000f000003c733f1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c03ccffecc0cc30cf30ff8c0fe00ff8003e00fc80ff2300f80ffe
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 4603911207
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc0dc0cb0310003c0000c4c0d
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbff200fb3f233cbcf20fc8ff2
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c464tll c464tlr
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cffe0ffb3fe33fbc3e03fb0fef3fbffe
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 4568743207
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf068002ea500016fd8a060de800058986fa00016240000002281000000004020d4800010086d200004000004bf6281
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeefdbf04f0daf32fc1dc36bccbf0770d800efc1dc36000ba940780172ab53c36003bf04003af32fc1
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034416041637) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c2a002f324f0ddbf6fc1dc376fdbf0770dcbf6fc1dc36efdbf04003cbf6fc13c372fdbf04003dbf6fc1
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x86e00001cb8000665fb1e0001fb7ec780007ec538201e005cabb61b80172aed00000114e08078000068a
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3782389841097) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034478907329) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e1fb7f768078665fdda86e1997f76807801dfdda86e005e7728078017995686e005e655a1b801dfdda
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c36002e5da1b87edfb6e3c1a002e5da1b8665fb6e01e0077edba1b801dfb6e01e1997edb80787edfb6e
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317267893722) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c36003a1fc003dbf6817dc36002e19c003bbf68173c1a000120f70d8000483000e000a05c003cbf6817
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdc376fda1ff70dcbf687f3c376fda1ff70dbbf687f3c36bcca1ff70daf3287f3c36efda1fcf0dcbf687f
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3783195158655) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3783195146614) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317134859706) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xfdbf997c0ef8179b7ed2fd9dfb2f32001c002c0010000), (unpackWindows 7 3 5 0x1b86cf0dc37001e078340038000), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034416041637) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3782389841097) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034478907329) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317267893722) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3783195158655) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3783195146614) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317134859706) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 4571943207
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a0407bad70a4801ef05c2920fbbae0ba403eef05ae90007bae0ba4001ee05c2920fbbad6ba403eee05ae90007bad6ba403eee002e90000000001007352000040007b800ba4001ee05ae90007bc16ba40
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38174cdd01f2b5c174407cc1705d13ef2b82d744fbcc16b5d101f2b82d74407c81705d13ef2b5ad744fbc816b5d101f2b5ad744fbc800b5d13b9a000b29407c800b5d101f205ad74407cc16b5d1
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983335368073) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe05ae198003ae12dba3b9a002e1980002e1291e0000b5c2478000417091e01dc05c24d8000425238200000114e080002e1238201f705d3374003ad74cdd01f6b5d3374003c174cdd000eb853374077000068a
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ae12bcb000f05c2f2c07dc170bcb000eb5c2f2c0038170bcb01f605c2f2c07dad70bcb3b9a000120c003ae0b866000eb5c25b8003c16b866000eb5ae19807dad6b86601f705ae1980038002717
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33690138726) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33690176733) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb84a0b82d7002e0b82e0b5ad6b02d6002c0010000), (unpackWindows 5 3 5 0xfb01dc77340038000), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983335368073) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33690138726) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33690176733) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 4575143207
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbc3dc0c80f2c0c7c310003c0000c4c3d
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f30ccc0ff3c8ccef33bc0f
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 4600743207
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfdc0c7c310003c0000c4c3d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccfef3f8c33c3c8cf2fff703203cbcf2
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 4603943207
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233c80f2c3cbcf2f0f7c3130f40310003c00c0c7032
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfec0fb0fef3fbffe
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 4546375227
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031c0300cc0003c0000330cc
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f2f0f703203c8cf2
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 4546375287
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc330ccc0003c000333ccc
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f33cbcf2c0c80f2c3c8c33
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 4546375327
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc03c3000cc00c300f3000030330c00cc00fc0000c0330000000030003c0033300
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3103330cccc00330fc0c3cc30c0cc0f033300c3c030c00c3f300000c0c0333c0c
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc32cccf4c03230cf73c3d00cf4333d330f7303d030f4c03d00cc4003d0c0f43c3d
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcf03c330fcc03f3cf30c03c3c0fccccf3033cf0cc0cf2003c8c0f2333cb30f3
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 4546375387
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303d00cc4303d33330c0cc0333000313f3000cc00f30030c000000f0003c30000cc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccccc03330cccc300f333c8c0f2033c8c0320ccf7333d003cb3033
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 4546375427
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f2f0f703203c8cf2
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 4546375447
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f0031c0c70fc0003c0003f0cfc
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 4546375487
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f0031c0c70fc0003c0003f0cfc
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 4552783207
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f10003c0000c70f1
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc3f4cfd30f7c3d03f7cfd
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338ff2ffcb00ef3c83f203cb0f233cb3f2
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf30ccc0fcf38fceff3bc0f
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 4555983207
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33800ec0380cecfc8ff233cbcf20fcbff2
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf30ccc0fcf38fceff3bc0f
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 4559183207
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203cbffdcff4ffd00c8cfdf3f40fd30f7c3dc3f43fd
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce3f3b0cec0380ce0f38ff2ffc83f233cbcf2cfc800e
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fc0f033c00f00ccc33303f0cf
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 4568783207
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xecbbb74db1000e2ccf6c4003bb74db13b2e2cbb6c407600599ad65e001666b6ecb8b2edb13b16000b2940004f7428100014dd0a060b48000100000000004018b4800010000000008a06f058002ca5
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x199ee8780006e9ba1e01d8000162800000453820001ba14e09978000058a3b2e2ccf704ecbd374db1bb2f4dd36c6ecbcf74db1000f3dd36c4ecbcf74db1000f4dd36c6ecb8b33dc1
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215784889777) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f05800048365d9ba6e978ec5800048365d999ee97997665dba5e01d999ee9780766e9ba5e65d9ba6ef49976667bbd201d9ba6ef4997665dbbd265d80165d3807665dbbd201d999eef4807665dba5e
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b2f4dd19beecbd37466f3b2f3dd19bcecbbb7466fbb2eedd19beecbcf7466f3b2e2ccd9bcecb8b2e66fbb2e2cb99bc003d374617000eedd185c003cf74617bb2e000a19eecb8b3366f
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533847) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749662669754) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ba6f33de5db00b34dd27ba3b7416662cb80010000), (unpackWindows 9 3 5 0x5d973b2ecbc197600ecbc16762c0038000), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215784889777) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533847) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749662669754) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 4575183207
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7de697a38001378e692007dd297a3801f71cd28e007d8057a3801f77a5e8e007de694a3801f62bd28e007dd294a38000000004018b4800010001f77a528e007dd2f4a38
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38af4bed000f4bd2fb4003de94bed000e2bc72c4003d294bed000f9a52fb4ec58002ba500011cd2e94000529789d00014bc4a04000669728100017a5e27407600578ad
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x760af475e01d94bd1d780765e9475e01d99a5dd18076529475e01d99a51d78076005774601d94a5dd18076000058a00017894e0800052e5382000178e64780765e97746
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38aeedb3000f4bbb6cc003de8edb3000f9a5d85c003d28edb3000f9a3b6cc003d2f1617000f4a5d85c00380026173b16000120c0004732483000e2bc585c003de97617
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31750047582) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x178e734bde97a52e015e39a52f415e99a52f4a5294a5e22bc40010000), (unpackWindows 4 3 5 0x1d8762c0038000), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31750047582) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 4584783207
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff1c0c4c310003c0000c43f1
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb03e03fb0fecfc8ff233cbcf20fcbff2
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 4587983207
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03230cbc32cff4ffd33f7cfd0ff7ffd
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe3fcbff2f3c83f2cfcb03e
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf30cfc33cff8ffefff8c0f
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c484M : Machine 4 := unpackMachine4 4591183207
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3feffcb03ec3fb3f233cbcf20fc8ff2
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 4597583207
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf103cc40cf1cff000fc00ff0000310cf003cc0cf30030c000000f000cc30333c0
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2303f4cf3d003f4c03230cf7303d00cf733f100fc433f10c0f40f3d
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff8cffe00ff8c0fe333f8c3fe30cf8cff2300f8c3f2333c803f203fc8cf3e
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf0cf3c3ccfcf33f33cf0c33c3f0fcfc3c330f0c03f300fccc3f30cf
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 4600783207
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10003c0000c7cf1
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffbff2c0fb0fe0fcb3f2c3c8cf2f3c8ff2
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 4603983207
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3feffcb03ec3fb3f233cbcf20fc8ff2
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 4568791207
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c8303dcc0f4c03200cc4333100000f000000c73331
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce333c800ce3033b3033
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 4575191207
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f20ccf7303d00cf7333d000c43cc03f30030c000000f0003c300303d
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3333ccccf300fcc0cc0cce3333800ce033c8ccf2303380333
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4597591207
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b16000b2957658002ca5ec162cd7560000000228100019aea674f05804fd58ec16013f562cb48000100000000004018b48000100000e2cd74c0f058b35d58
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ec0166ab8003bf53ec201d8000162a0bb000058a01d80166abbbd866ba9ad00000114e0807866ba9ad3f6027ea6b7bd809fa9ad3f619aea6b40005753382
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32222718381) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f602cd57abbd80b355ea3f60013d7abbd8004f5ea01e02cd57a8fded753ec2ef7b5d4fb08003d753ec23f7afd4fb0bbdebf53ec201fb5d4fb0a0bb00027e6
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c160166d5fb058059b5701fb9aea13cfdee6ba84fef7b9aea13cfde89fa84fef7a27ea13fb058002b3f5d96000120c003800261701fa27ea13c003e6ba84f
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088678019) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34023489218) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae84fd0059166a013c0010000), (unpackWindows 14 3 5 0x3bde9fbd01fb05dbbd81fb001e003b1765f60b3c16762c0038000), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32222718381) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088678019) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34023489218) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 4600791207
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10003c0000c7cf1
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0c80f2c3c8ffdf0f43fdcff7ffd
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfeffcb03e0fcb3f23fc80fe
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 4603991207
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f3cb0f233c83f2c0c8c3df0f40310003c00c0c40f2
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 4549599207
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f003b00e30cfc0f
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 4552799207
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f003b00e30cfc0f
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 4555999207
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8032c0c80f2c0c4c3d0003c0000c7c3d
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf30ccc0ff3c800ec03bc0f
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 4568799207
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3cb303d300cbc032300c7c03100000f000000c4303d
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cf00ffc03c00cfc003b30333c3cbf0f200038300f
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 4571999207
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8c32f0c8c3df0f40310003c00c0c4032
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f033f0cf30cfc33f3c800ec038c0f
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 4584799207
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cbc3dc0c80f2c0c4c310003c0000c4c3d
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f033f0cfc3f8c3300fb03e03f8c0f
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 4587999207
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03230c80f2c0c4c3d0003c0000c7c3d
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0ccc0f00fb03e30cfc0f
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 4591199207
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f00fb03e30cfc0f
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 4603999207
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f00fb03e30cfc0f
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 4613447547
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c73fc00c703103f30fc000003cc0f03fc
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbff1c0c80f20fc73f1c3c4cf1f3c4ff1
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3b0ce333bcce3fcbff2f3c83f2cfcb00e
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3f3bfce30cfc0f
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 4616695207
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330330c03c30ce300c800f2cc338f031000373000000003000000c4c00d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 4616775207
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d3c0c40331300f43cc0cf30330c00000030c0033000031
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f333c830ce003c8c0f2033cb30ce
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 4629447227
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2f0cc4033130cc4c032000c4c30cf0c3300c00000000c000c30f031
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3f300fcc0cc300f0cc3ffcf20c33b3cf2033c83cf23f3cb30ce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 4629447267
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c7031f0c4f0c000030ccc33f0c
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303cccec3c8cf2f3cbcce
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 4629447367
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x50453823f5f7d36fa4000004538282f2dbe9b240004a8228182f25be9b24fd78005be982d20000a0400396fa974000edbea5d007800ba92c000000004000006a5410001e1a6ea4b00000002281
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1fba6e9f2cf05df52cd3000f2a0a05cf058000483000e000a05c07e80ba7cb000edd4bb0807ee9b7d3e000e5d4bb08f058005d2601e1a9516280005f52a1e01fa02df4f8f05df4dd66
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212256138) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x36fa2df5a6e805d69b7016fa952fa95f4d000b2a080010000), (unpackWindows 5 3 5 0xfd01e0782c0038000), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212256138) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 4629447467
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c7031f0c4f3c000033cccf3f3c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303cccec3c8cf2f3cbcce
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 4629447567
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f2033c8c032003c8c0f2f0cf0003100000033c30cf0f031
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3c300fcc03c330f0c33b30cecf3c8fcf2ff3cb3033
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 4632655207
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2f0c34030d30c34c03230cc4f03100cc700c00000000c0000c7c331
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3f300fcc0cc300f0cc3ffcf20c33b3cf2033c83cf23f3cb30ce
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 4632695207
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77497493573625a497640005a422810001495a47407700b4935000eba4ace1cd48000281000000004000004ad2100000e5a4ace00000002281
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b495a32cee68000483000e0009c5c003da4271701dd2b49a28ee68005a2600000114e08000484538201dc0001a28ee6d24ba46
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982310458841) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1495a4ba00b495a4ba48b49524b000b69080010000), (unpackWindows 4 3 5 0x1dc77340038000), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982310458841) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 4632735207
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3d00c70310000cc0f303c31
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff338c33303fcf203cb0f233c8cce
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 4632775207
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8033100cf4c33dcf3000031000000cc00f300f031
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f0c33b30ce303c80cf2333cb3033
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 4635847207
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e602c6344079d2348b93de6001634407996348b9000000004018b4800028100000008a04079c6348b9
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a39c78000468e38201d80001628000004538201e718c6344079d2318d101e71a4634400051ce382
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32638179537) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf48c69380039631a4e000f18c6938003968ebb2000148d1c78ec58005a2601d802d1cb807b80b1a4e
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf48d26ec00396349bb000f18d26ec003c68e9bb000e58d1d78ec58000483000e000985c07b80b49bb
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013520974) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615134) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x52348c6858d005a4691a46318c4b1880b18d1c00140010000), (unpackWindows 5 3 5 0xf701d8762c0038000), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32638179537) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013520974) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615134) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 4639047207
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233cbc310000031c0c7032
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0ff338c33303c30f
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 4661447227
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe30ccc0f33cbcf2c0c80f2c3c8cfe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 4661447287
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003130f33c3cc000c403cc0000000c0c030303cc
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2003cb00f2303cbc33100cc7033130cc4c032
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe3f3cbfcf2000f83cf2c33c8ccf2f33cb3cf2
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cf3cc3ff30f0033c330fcc0cc300fcc03f330f
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 4661447467
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c7031f0c4ffc00003fccff3ffc
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccfec3c8cf2f3cbcfe
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 4664695207
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77497593573625ac97640005a422810001595a47407700b5935000ebacace1cd48000281000000004000004ad2100000e5acace00000002281
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b595a32cee68000483000e0009c5c003da4271701dd2b49a28ee68005aa600000114e08000484538201dc0001a28ee6d64bac6
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982310589913) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1595a4ba80b595a4bac8b59564b000b69080010000), (unpackWindows 4 3 5 0x1dc77340038000), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982310589913) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 4664775207
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c43cf103cc4f03100cc430f1cff000fc00ff003cc0000000cc0cf3000031
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f230ff4cf3d00ff4c03230cf73ff100cf40ff10cfc733f10ffc40f3d
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff80ffe333f830fecc3f803fe33cf8c03e30cf80ff2333c8c3f233fc8c0fe
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cfcc33f3ccfccf3f330f0fc3f300fcc0cc300f0cc3f3f0f
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 4667847207
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcb03ecfcbcf20fc8ff2c3cb03203cb0310000031f0c4cf2
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf303fc0ff33cffefff83fe33fbcfecff8c33
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 4866247227
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0c8031c0c40cc000000cc3300f2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 4866255247
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0cb03100370cc00000cc00c40f2
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 4866279247
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c800f2c03cb000d30cc7c331300c80331000c700313033000000030300c0f03330331
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3f330f3cc3f300fcc0cc300f0cc3ffcf2cf3c8fcf2f33c80cf2c33c8ccf20f3c80033
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 4866303247
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0cb03100370cc00000cc00c40f2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 4866319247
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cc000c400cc30330cccccc3003cc00000000c00c3033cc0
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c30dc03370ccdc3034030d00037000d03037030d
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc330f0ccc033cc0cc0c33033c8ccf230cc800f2303c80033
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c3c0fcf03c330fcf3cc300f30ccf3333cc3cf300f
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 4879047267
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc40310f333ccc0c73c003330c000000c00f030cc
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec0383f233cbcf2cfcb33203cb032fcc40320ccb0f2
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc33300ccc333ccfcce0f3b0cecc380ce333b3ce
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf3c3ff0f333fc0f0c3f00f3fcc00f303f30f
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 4885447267
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c31300c8303130f300031030c4c30030330cc0000000c00000c00cccc
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f3333cc0cf3c33cc3cf030e0033b000e30cc800f2c303b00ce
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 4888647267
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f0038cf2f3c8c3303cb031c0cb0cc00000cc00c70f2
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 4866255327
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d300c8003130f30cfcc030c43f0030330330000000030003c00cccc
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f33f3cc3cf3cf3cffcf3c33ccccc00f230cc8cf32cc0cf3f33
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 4866263327
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d00cc7033103034c0cc000003300ccc000031
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3cccf2003c8c0f2033cb3033
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 4866271327
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f30cccc00f303f0000000330003c00c0cc
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc8cc3200cc80c0d33f300031030c4c032
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c532tll c532tlr
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3ff30c03f33f3cf3cc33f30ffcf30f3cfccc30f3cf0cccf32003cb3033ccccc3cf3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 4866295327
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332000c40c0d300c8cccc30f303f0000000330030330cfcc
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 4866303327
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332000c40c0d300c8cccc30f303f0000000330030330cfcc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 4866311327
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc32000c8c032030c4cfcc000c40c0d3333000cc3033033000000003000fc00c3cc
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff3ccccc3c33cf0cc303333cc800f2cc0cf3f33
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 4866319327
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20bc268da4c01e16ebe8b00038134d40000fd7d35000006adda1c000000004000006ac910000016ed04000780009a2c
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4538200009a6ac740003e9ab1d01e0da6acb4000592228182f0fa36930f05d1b4d6000000008a040007682281
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249546324556) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x535648382f0da6a76a0bc3e9a9da3c16000120c0785bb458a00014114e08078000058a01e1ab2562a0bc269a9da
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e27d7d1bad78981346eb5e2746d1bac003d356ec3000f648a05c003f6828173c174d5b09cf05eadd7d3
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534359) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38032258) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1ab75f4d369a4d354d5adda75f4a36804d2dd7be8d6d1a9a375648009ed0564880010000), (unpackWindows 5 3 5 0x417801e0782c0038000), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249546324556) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534359) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38032258) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 4866335327
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc0cc0031000003300303300c3d
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 4866351327
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f30c0cc333303f00000000c000cc000f0c
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc8cc3230cc80c3d33f303fcc000c4c032
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c538tll c538tlr
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cfff30c03cf3f33f3cf33f3cffccf0f3cfccf30f3cf0cc3f32003cb3033ccccf3cf3
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 4866359327
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8cc32030c4cfcc000c40c3d33330c0cc0333033000000003000fc00c3cc
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff30fccc3333ccccf303333cc800f2cf0cf3f33
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 4866375327
noncomputable def c540tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf5b56ce0ee5a5b2b40000e04cace1cb835ad92c82e0d6b64b0003cad5b3872e096b64b1cb8012d92c82e004b64b000056d5100000000004000004ad510001dc00264b20b825ad92c
noncomputable def c540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82e0d95aab40775ab6aad01dcd95aab40002656a9d00016adaa75cb83656aad00000008a04ee5d6d5b405c175b56d00ee5cad5b403b96d6cad01705b5b2b405c172b56d000005aa2281
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582063889216) c540tll c540tlr
noncomputable def c540trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x72e12b5576a0b84ad55da72e0d6c9769cb825b25da82e096c976a0b835b25da72e004c97680774ad558a01dd5b55628000544538282e16adaab4000004538201dc000162a0b801325da
noncomputable def c540trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b976ada15d705dab68573b96d95a15cee5a6568575c16995a15d705b6568575c1696b5b2d70580096cb5c1604b5b2c003800271782e15b55768ee58000483000f6a89c5d705b5ad6cb
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973628523994) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973632592557) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x16ad9b2b2656adab2b55ad925b20264d6b52d6812d00136a880010000), (unpackWindows 7 3 5 0x105c1cb800ee5c16772c0038000), c540t⟩
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tll.values = true := by
  decide +kernel
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlr.values = true := by
  decide +kernel
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582063889216) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trl.values = true := by
  decide +kernel
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trr.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973628523994) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973632592557) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 4866391327
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332000c40c3d300c8cccc30f303f0000000330030330cfcc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 4869447347
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3030ccc300cc0f0000c0000300030300c
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8f31fcc7032f0c433100c703130c7331
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338ccecfcb00ec3c8cf2f3cb30e
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0ffc3cccf3fccc0f30ccf3333cfc0f
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 4875847347
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73310f333cc00000ccc330031
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c8cf2f3cb33200cb0320cc80f2
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383cecc380ce003b00e0c3b0ce
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3c3ff0f333cc0f3ccccf33fcfc0f
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 4879047347
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc40310f333ccc0c73c003330c000000c00f030cc
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec0383f233cbcf2cfcb33203cb032fcc40320ccb0f2
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc33300ccc333ccfcce0f3b0cecc380ce333b3ce
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf3c3ff0f333fc0f0c3f00f3fcc00f303f30f
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 4885447347
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3230cc83f31030c43331300c8c3cc33f30c0cc000000300333300031
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fcf3cf33f3cffcf3333cfccf3033003c80ccecf0cf30f3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 4888647347
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2cccc4c032003c8033100000c0cc000c43331
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3033333c80cce33338300f
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 4895047347
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f20ccc73331300c8cccc000c4c0cc000000cc0033300331
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f33330c03f300fcc0cc0333333c80cce333383333
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 4907847347
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf23c3cbf331300cbc032000c4333100000c0ccf0330f331
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03ffcfecc0cc300f033f83cfe0ccf8f33efccf8fcfe
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c549M : Machine 4 := unpackMachine4 4911047347
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c43cc00000ccc3333cc
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cb3323cc7f31c0c80f2
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfcfecffb0fec0fb33e03f8cfe
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3ff0f333fc0f33ccff3303cf0f
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 4920647347
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c80ff10ffc4c0320ccc403f100000c0cc000c433f1
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f30330c03c33cf30ff80ffe303f80cfe333f8cffe
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 4923847347
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73310f333cc00000ccc330031
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf2c0cb33203cbcf2
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfeccf80fec3f83fe
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f33ccff3303ff0f
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 4927047347
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc43f31000c43331cccc4c3cc03f30c0cc000000fc000f30cfcc
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3e303f8cff2300f8c33e033c8ccf2300c800f2303c8c3f2
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfcc3cf3cf3cc03f3cc0cc30f3333f8c3fe33ffb30f3
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3f3f0fcc33f3ccf0cc3f330fcffcc300fcc03c3f0f
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 4879047367
noncomputable def c553tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17725ada4801dc96b692012725ada48d49c96b6920077000982c00000000401cbd000981cd634002607000025ada48
noncomputable def c553tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x358d35ad85c72f496b617358d25ad85c72f4d6b617017735ada4801dcd6b692012735ada48d49cd6b692357735ada48
noncomputable def c553tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3674115594824) c553tllll c553tlllr
noncomputable def c553tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ee5b5ad87cc6b004b61f0ee5b5ad87c9396d6b61f2ee5812d87c000e04b61f0ee5812d87c939604b61f17ac012d87c
noncomputable def c553tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17abb5b4eb95ea4d6d3ae71a935b4eb9002ed6d3ae4003b5b4eb9c6b0d6b61f000000022810000d6d0a0400935b4eb9
noncomputable def c553tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626775148668) c553tllrl c553tllrr
noncomputable def c553tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3679981705824) c553tlll c553tllr
noncomputable def c553tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x369d91e0000da14e08077000058a000096c247b58d00003825eb004d3ba71ac0134ee972f40000e080000045382
noncomputable def c553tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17735b092e01dcd6c24b812735b092ed49cd6c24b817725b092e01dc96c24b812725b092ed49c96c24bb57725b092e
noncomputable def c553tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3679981669414) c553tlrll c553tlrlr
noncomputable def c553tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38130fbad63496b70d9cbd35adc36d634d6b70db58d012dc3672f400270db58d0009c3672f404b70d9cbd25adc36
noncomputable def c553tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7735ad5d2d49c96b574817725ad5d2d5dc96b574807725ad5d272f4da76f2b58d369dbcad5dc002574812725ad5d2
noncomputable def c553tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57269194) c553tlrrl c553tlrrr
noncomputable def c553tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3674132384046) c553tlrl c553tlrr
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3413347356345) c553tll c553tlr
noncomputable def c553trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cbd35b0be2d634da76579cbd25b0be2d63496c2f88000369d95ed49cd6b574817735ad5d2d5dcd6b5749cbd369d95e
noncomputable def c553trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24e5b5b0fea5eb004c3fab1ac0130fea3b96d6c3faa4e58130fea72f49a76f8b58d269dbe23b9604c3faaee58130fea
noncomputable def c553trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3680037964770) c553trlll c553trllr
noncomputable def c553trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ee58000d27c6b0000120c0038002717000ed6d1c5f1a380004835eb0d6c3fab1ac35b0fea5e8e000120cee58000483
noncomputable def c553trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee5a5add37bb9604b74dd7ac012dd37c6b004b74dcee5812dd37c6b0000349d7ac0009d37c6b000274de4e5812dd37
noncomputable def c553trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626718866727) c553trlrl c553trlrr
noncomputable def c553trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222758166506) c553trll c553trlr
noncomputable def c553trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7f80096c3bb96d6b74dd7ac35add37c6b0d6b74dcee5b5add37bb9696b74dd7ac25add37c6b096b74de4e5b5add37
noncomputable def c553trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24e925ad6c35eae04b5b0f1ab812d6c33ba496b5b0e4e9012d6c3d63e0025b0c009012d6c33ba404b5b0eee9012d6c3
noncomputable def c553trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975550777027) c553trrll c553trrlr
noncomputable def c553trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31abb5ad6c393a4d6b5b0eee935ad6c35eaed6b5b0f58fa5ad6c35eae96b5b0f1aba5ad6c372fe96b5b0cee935ad6c3
noncomputable def c553trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31abb5b4777c6a4d6d1ddc00bb5b47775eaed6d1ddc00935b4777d63ed6b5b0d7ab8134777c6ae04d1ddd7a935b4777
noncomputable def c553trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975607023299) c553trrrl c553trrrr
noncomputable def c553trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223680898755) c553trrl c553trrr
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535546608951) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79244744146) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6b6804d1ad6a5ad025a00240010000), (unpackWindows 20 3 5 0xd634e5eb1ac2f58c6aebd5c00be3525ea4004b57702eed49c09380775dcb9396772c0038000), c553t⟩
theorem c553tllll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllll.values = true := by
  decide +kernel
theorem c553tlllr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlllr.values = true := by
  decide +kernel
theorem c553tlll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3674115594824) c553tllll c553tlllr (by decide +kernel) c553tllll_closed c553tlllr_closed
theorem c553tllrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllrl.values = true := by
  decide +kernel
theorem c553tllrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllrr.values = true := by
  decide +kernel
theorem c553tllr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626775148668) c553tllrl c553tllrr (by decide +kernel) c553tllrl_closed c553tllrr_closed
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3679981705824) c553tlll c553tllr (by decide +kernel) c553tlll_closed c553tllr_closed
theorem c553tlrll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrll.values = true := by
  decide +kernel
theorem c553tlrlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrlr.values = true := by
  decide +kernel
theorem c553tlrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3679981669414) c553tlrll c553tlrlr (by decide +kernel) c553tlrll_closed c553tlrlr_closed
theorem c553tlrrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrrl.values = true := by
  decide +kernel
theorem c553tlrrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrrr.values = true := by
  decide +kernel
theorem c553tlrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57269194) c553tlrrl c553tlrrr (by decide +kernel) c553tlrrl_closed c553tlrrr_closed
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3674132384046) c553tlrl c553tlrr (by decide +kernel) c553tlrl_closed c553tlrr_closed
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3413347356345) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trlll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlll.values = true := by
  decide +kernel
theorem c553trllr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trllr.values = true := by
  decide +kernel
theorem c553trll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3680037964770) c553trlll c553trllr (by decide +kernel) c553trlll_closed c553trllr_closed
theorem c553trlrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlrl.values = true := by
  decide +kernel
theorem c553trlrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlrr.values = true := by
  decide +kernel
theorem c553trlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626718866727) c553trlrl c553trlrr (by decide +kernel) c553trlrl_closed c553trlrr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222758166506) c553trll c553trlr (by decide +kernel) c553trll_closed c553trlr_closed
theorem c553trrll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrll.values = true := by
  decide +kernel
theorem c553trrlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrlr.values = true := by
  decide +kernel
theorem c553trrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975550777027) c553trrll c553trrlr (by decide +kernel) c553trrll_closed c553trrlr_closed
theorem c553trrrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrrl.values = true := by
  decide +kernel
theorem c553trrrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrrr.values = true := by
  decide +kernel
theorem c553trrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975607023299) c553trrrl c553trrrr (by decide +kernel) c553trrrl_closed c553trrrr_closed
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223680898755) c553trrl c553trrr (by decide +kernel) c553trrl_closed c553trrr_closed
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535546608951) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79244744146) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 4885447367
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc8cc32000c4c0320ccc833cc33f30c0cc000000c00333303fcc
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cfcf3ff33ffccf0f33f3cf3c3303c3b3033cfccf33f3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 4888647367
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc8cc32030c4c0320ccc8cfcc0ff30cccc00000c0cc0cf300031
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cfcf3ff33ffccf0f33f3cf3c3303c3b3033cfccf33f3
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 4895047367
noncomputable def c556tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3333003cc30f30c0cc0000000c0003300ccc
noncomputable def c556tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c80331300cb3fcc03f30cfcc0ff300031
noncomputable def c556tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c556tlll c556tllr
noncomputable def c556tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f20fccb3f32003c80f3230cc83332cccc8cf32
noncomputable def c556tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c38c30e03c38c00e333c8c3f233fc8cc0e
noncomputable def c556tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c556tlrl c556tlrr
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c556tll c556tlr
noncomputable def c556trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c33cf0cc303333338c3ce33f3b3033
noncomputable def c556trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cc3cf3cf3cf30f30fccf3f330c3ccf0f3
noncomputable def c556trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c556trll c556trlr
noncomputable def c556trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c300fcc03f3ff3ccfccf3f30ffccfff3
noncomputable def c556trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0f0cc3f330f0fc3f30cf
noncomputable def c556trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c556trrl c556trrr
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c556t⟩
theorem c556tlll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlll.values = true := by
  decide +kernel
theorem c556tllr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tllr.values = true := by
  decide +kernel
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c556tlll c556tllr (by decide +kernel) c556tlll_closed c556tllr_closed
theorem c556tlrl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlrl.values = true := by
  decide +kernel
theorem c556tlrr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlrr.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c556tlrl c556tlrr (by decide +kernel) c556tlrl_closed c556tlrr_closed
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trll.values = true := by
  decide +kernel
theorem c556trlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trlr.values = true := by
  decide +kernel
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c556trll c556trlr (by decide +kernel) c556trll_closed c556trlr_closed
theorem c556trrl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trrl.values = true := by
  decide +kernel
theorem c556trrr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trrr.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c556trrl c556trrr (by decide +kernel) c556trrl_closed c556trrr_closed
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 4920647367
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f803f203fc833320ffc4c032003c833f1033c43cf1000c400003033033cc0c3c40ff1
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0f33c33cf0c03cf0f33f3cc30cf33ff8c3fe03ff8ccfe33cf8c0fe00ffb3033
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 4927047367
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff30003103f30cfcc0ff30c3cc0cf30c0cc0000003c000f3333cc
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f80f3e033c8c3f233fc83f32cfccb3332300c8333203cc800f2
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3ccfcf33c3cc0cf30f3cf30330c3ccc3fe303f8ccfe33ffb30f3
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3c3f0fcc33f3ccfcffccfff3ccfccf3f30ffcc300f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 4866247387
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c80331300c800f203330cccc000000cc0303300031
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c3333333cb303300ccf3333
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 4866295427
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f0c03ccc0f0f000000003000cc000003c
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c00f2cc0cf300d00034c00d0c034c032
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 4866319427
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0313037c0d03f30fc0003c0030f0031
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303fcf203cb0f233c8c33
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 4866375427
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f2f0f703203c8cf2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 4866295527
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8cffc000c40f0d0ff00c0fc000000c000cf00ccfc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c3333cc800f2cc0cf3f33
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 4866303527
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80031030c40f0d303f0ccfc0000033c00ff00cffc
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c3333cc800f2cc0cf3f33
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 4866335527
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc0cc00310000033c0303f00f3d
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 4869447547
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cff0031c0c70fc000003c03f03fc
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cbff10fc73f13fc7032
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b0ce0f3bff20fcb3f23fcb00e
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0fff38c33303cccf
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 4875847547
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f200cb03203c8cf2
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c567tll c567tlr
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cfce0f3b3ce033bff2003b00ec33bfce
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 4879047547
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4f31fcc433100c7031ccc43fc03f30fc0f0000003030c0cf033fc
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2f3c83f23fcb0f2ccc80f2c0c8ff1ffc40320cc8cf2
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f333cc33300ccc333cccfce0f3b3ce333b30e033b0cef33bfce
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 4885447547
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80c310cfc43ff1333f0cffc000000f00303f00031
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f33f3cffcc300fcc0cf3c3333cc800f203f3b3f33
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 4888647547
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f31cccc40f3100cc43c31cf0c433310c0c4cffc000c4ccfc00000c0fc30ff33031
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2033c800f2303c8ccf230cc8c032330c83ff10cfc733f1cffc4cf32
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3ccccf3f33cc0cc0fce33f3b3c3333338c0ce03338cf0e33038c30e00338c3ce
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc33c3f0fcfc3f3ccf0cc3c3c0fcf03c300fccfcf3ff3cc03f330f
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 4895047547
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff1ccfc43ff100fc4003100cc433f130ff00cfc333f000fc000000cc0303f0cffc
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ce30c38cf0e300380ff233fc8cc0e333c8c0f2033c8cf32330c8c332003c8c3f2
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3cc3cf3cf30fccf333303ccf3f33cf0cf30330f0cccfce30f380fce0c0cc3333
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf0cf3f30cfcf33f33cf0fc3c330fccc3c3c0f0c03f300fcf03f3f0f
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 4911047547
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbff1c0cb0f2cfc70310fc70fc00000fc00c4ff1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecffb03e3fcbff2c3fbffe
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 4920647547
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c83ff1300c833f100000c0fc000c40ff1
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c300f0cf3ccffe303f8c3fe03ffb3033
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 4923847547
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbff1c0cb0f2cfc70310fc70fc00000fc00c4ff1
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecffb03e3fcbff2c3fbffe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 4927047547
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc4cffc000c40f3100ff0c3fc000000fc0303f00ffc
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff2033c8c3f203fc8c03203fc43ff1cffc400f2
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f30c3cf30f30cfcccffe303f8c3fe03ffb3033
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3f0f0ffcf3ff30c03f30cf
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 4872647567
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf200c703100000fcc3f3032
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c33
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 4879047567
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f31c0c73fc00c4331c3f33c003f30c000000c00f003fc
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00e3fc83f2cfcbff233c80f2c3c833200cb032cccbcf2
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f33cccc330ccc0f3cf3bcce0f3b0cecc380ce3338033
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cf3c3c30fcc3cc0f003f00ff03ff0f
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 4895047567
noncomputable def c578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3f00cfc333f03cfc303f030fc000000cc0003f330fc
noncomputable def c578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f230cc8cf32003c8c03233ff0003100cc4cc32
noncomputable def c578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c578tlll c578tllr
noncomputable def c578tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e33fc83ff2cffc833f2333c803f230fcb33f2
noncomputable def c578tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccef3c38c0cef033bc30e3303bcc0e30c38cf0e
noncomputable def c578tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c578tlrl c578tlrr
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c578tll c578tlr
noncomputable def c578trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0cf30333c0cc3c3333f3bcfce00f38c3cef0f383033
noncomputable def c578trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3cfcccff33cc3cc0f330cccf33333cccc3f33
noncomputable def c578trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c578trll c578trlr
noncomputable def c578trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f0cc3f330f0fc3c3c0fcffcc300fcc03f3c0f
noncomputable def c578trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcfccf3cf3cfcff3f3ccfcc33cf0cf0f33cfccf
noncomputable def c578trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c578trrl c578trrr
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c578t⟩
theorem c578tlll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlll.values = true := by
  decide +kernel
theorem c578tllr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tllr.values = true := by
  decide +kernel
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c578tlll c578tllr (by decide +kernel) c578tlll_closed c578tllr_closed
theorem c578tlrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrl.values = true := by
  decide +kernel
theorem c578tlrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrr.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c578tlrl c578tlrr (by decide +kernel) c578tlrl_closed c578tlrr_closed
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trll.values = true := by
  decide +kernel
theorem c578trlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trlr.values = true := by
  decide +kernel
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c578trll c578trlr (by decide +kernel) c578trll_closed c578trlr_closed
theorem c578trrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrl.values = true := by
  decide +kernel
theorem c578trrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrr.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c578trrl c578trrr (by decide +kernel) c578trrl_closed c578trrr_closed
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 4927047567
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3103cc43ffc03ff0cffccfff0c3fc0cff0c0fc000000fc000ff333fc
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8c0fe0ffcb3ff2300fb33f203fc8c3f2003c80cf20cfc8cff2
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f303fcc33f3cc3ccf0f3ccfcfcffecc0cc0ffe30ffbc3fe33ff830f3
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff3cffcfccf3cf3cf0ff3f30cf3c33c300fcffccfff30fc3c33cf
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0xfcc3300), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 4875847587
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x31e31375665e4b80c4dd599790000000021404e2e02537563040b8094dd58c000004c90850178c7894dd58c000002539531c0074000094cb1e31e0002531c000000000080000009532420080c7800094c72031e25375630
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x741d5a350b9e6d07568d42e39439d5a350b8c78c00001e262e03000007899050e7568d42e0074000002c280000002147020000090851c09e31e000007021d02d37568e05b40b4dd5a38180c7800001c0801d095324b0a
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355740562072449) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x50e5137563a3874144dd58e8e79b4094dd2d68e50e25374b5a4143894dd2d6a06d025374b5a40b800009313a031e00024c4e38b8000093138e2e075665b3278c79d5996cca031e75665b3240b81d5996cc902e025394c4e
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x31e30025375ecb80c0094dd7b50e2c025381dcc79b4dd590672e06d3756419db40b0094e0771d02d3953809c0007000090170001d3242405c740b000009032e03002537a58c78700000903000013953240c00070094e543
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479474274897550) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 570442346189870) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x2539494dd4dd5939530094e54c9000253242000080000), (unpackWindows 21 3 6 0x102e038b82031e78c78b81b31e6db4141d051439481b41e6d000741050e39438b80c31e31b40b1d02d438b0001c0000), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355740562072449) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479474274897550) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 570442346189870) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 4879047587
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93971ed3786ee5c7b4de100000008a0400045222813b971ed378407700098ac72f098f68c30cc000989c000000004000007629100000098f62730cc263da30
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cbc769bbb2c331da6eec8077769b92e749dda6e4bb177769b92e00009114e08077000058a66191ed37870cc000038200000114e08077762958a
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1616593505761) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17860000c276618000309c00047b1483000e0009c5c003c522717c5dc98f57499838000483c3300025919cbc263d646749c98f5748ee58000483
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee58131c775e1804c71dd78bc7b476f662f1ed1dbe4e58131c773ba51ed1dbe4e947b476f000e04c7aed7860131ee3661804c7b8eee947b476f
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023753788455) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974611252806) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x263d8f691ec4098f629001314880010000), (unpackWindows 17 3 5 0x619872f0cc5d78bddd293a4774b1773a4e01dccc317865dcb9396772c0038000), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1616593505761) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023753788455) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974611252806) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c582M : Machine 4 := unpackMachine4 4888647587
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333100cc433310f0c43031cc0c73c3133ff0c3fc03ff0c0fc000000fc0333f00031
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038cc0e30fc80cf2333c8cff2003c8c33233cc8c0320fcc73f31330c8c0f2
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3cf3cc33f3cfccf3c33ccccf30f333f38ccce30f38c0ce33c3800ce0333b3033
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc33c3f0fcfc3f3ccf0cc3c3c0fcf03c300f0ffcf3ff3cc03f330f
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 4891847587
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf31cfff0003133ff333fc03ff03ffc30ff330fc00ff0c0fc000000fc00c3f033fc
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2003c83f32cfcc80cf203cc83332cccc803320c0cb303230cc8cf32
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3cc3ccf0f33c0cccfcecc0cc30f303f3b03ce30f38c0ce0033b00ce00f3b0fce
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f3f3fcfccf3c03cf30f3c0fcf0fc3cfff30c03c3ff33cfcc0ff3cffcf30cf
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 4895047587
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c8c33203cc4cffc000c4c03230ff00cfc333f000fc000000fc0303f00ffc
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccce30f38cf0e33038c30e30338c3f233fc80cf2003c8c0f2333c8c00e
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfcc0ff300fcf30f3cf3cc33f30fccc3333ccccc3c330c0cf3033cf0cf3f33
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3f30cf0fc3f3f0fcf33f3c0f0cc3f300fcffcc300f0f03f330f
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 4907847587
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6c9a0002a98077000058a01dd98a56280000045382936a0000e0aada800038200009114e080000002281000098e627007700098acab6a00262700000000100000198a44024da800989cb36a00262700004522281
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d9a04c655db2681319576d5a04c655cee5c731b27000e0009c5c003c522717000e04c72ecee580004835d9a04c6b99b538000483b36a0025b1a4d900096c6ab640025b1acd900096c672ec98e5b180004731483
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878645541542) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4c731cc4098e629001314880010000), (unpackWindows 14 3 5 0x1cbb59b5ab6b26d6cd955b2936403b9766b6ad6c9a772c0038000), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878645541542) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 4911047587
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f8c0fe30fc800f2033c8cff203cc4cffc000c4c0fc000000fc003ff0c032
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3f0f0c03f300fcc33c0ff30ffcc33f333ffb3033ccfcf3ff3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 4920647587
noncomputable def c587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1000c40f310c3c40ffc000000fc0303f0cffc
noncomputable def c587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2003c80cf230fcb3ff1ccfc40ff10ffc4c032
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c587tll c587tlr
noncomputable def c587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f333ffb30330cfccc3fe300f8c0fe00ff80ffe
noncomputable def c587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3f0f0ffcf3ff30c03f30cf
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c587t⟩
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tll.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlr.values = true := by
  decide +kernel
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trl.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trr.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 4923847587
noncomputable def c588tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffc33ff3cffc0fff3c0fc000000fc0303f00ffc
noncomputable def c588tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c800f20c3c8c032ffff0003103cc7c032
noncomputable def c588tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c588tlll c588tllr
noncomputable def c588tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8f3f2fcfc833f2fc3c80cf230fcb33f2
noncomputable def c588tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8c03ef00f8fff2f3fc83ff2cffcbfff2
noncomputable def c588tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c588tlrl c588tlrr
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c588tll c588tlr
noncomputable def c588trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033c3ff8cffef3ffbc3fe00ffb03fe30ff80ffe
noncomputable def c588trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcc0ff3ccfccf3f3fcfcc3ff3
noncomputable def c588trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c588trll c588trlr
noncomputable def c588trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3ff0cf0cf3f30cf3c03ff00f0fc3cf0cf
noncomputable def c588trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcffcf3c0fcf33f3c3fcf
noncomputable def c588trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c588trrl c588trrr
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c588t⟩
theorem c588tlll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlll.values = true := by
  decide +kernel
theorem c588tllr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tllr.values = true := by
  decide +kernel
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c588tlll c588tllr (by decide +kernel) c588tlll_closed c588tllr_closed
theorem c588tlrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrl.values = true := by
  decide +kernel
theorem c588tlrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrr.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c588tlrl c588tlrr (by decide +kernel) c588tlrl_closed c588tlrr_closed
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trll.values = true := by
  decide +kernel
theorem c588trlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trlr.values = true := by
  decide +kernel
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c588trll c588trlr (by decide +kernel) c588trll_closed c588trlr_closed
theorem c588trrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrl.values = true := by
  decide +kernel
theorem c588trrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrr.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c588trrl c588trrr (by decide +kernel) c588trrl_closed c588trrr_closed
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 4927047587
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03e30fc8cff2003c80f31300c80cf233ff0c3fc03ff0c0fc000000fc000ff00031
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcc33f33cf0c03c3ff3cffcc3f0fccfcf30f30cfcf303330ff8cffe0c3cc0ff3
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 4930255227
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0c80cdc334031000000cc0c40f2
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 4930255347
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0c80cdc334031000000cc0c40f2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 4930255427
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc0340310000c0000f3031
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 4933471207
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f0038cf2f3c8c3303cb0cdc0cb031000003103370f2
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 4949471207
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd300c8c0cd030c43c3133334c300000c4cc0000000c00000c003031
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f3333cc0cf3c33cc3cf030e0033b000e30cc800f2c303b00ce
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 4981471207
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x876a22815d9760000991d94a4bcc3b5d583ba4bcc3b5d5874a4bcc3b5d58000000000228101dcb0660dd5874a4b0660dd58000ee00019848000000000010000000cc3b51005d9760001984894a4b0660dd58
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x4538200000ed44538292ecb00330ed994a52876ba92d0000700330eb95d9760000038201dd2876ba92d3ba52876ba92d74a52cc1ba92d000eecc1ba92d3ba52cc1ba92d94a52cc1ba92d74a52876ba92d
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022202255661) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3ba52cc3b55ea74a52cc3b55ea74a520660d5ea94976000195c201dd20660d5ea94a520660d5ea749760661daae949760661daae01dd200000ca6000eecc3b558a000000661da9eb2ed200000ca674976000195c2
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x94a4b0661db5792ecb00000b6794a4b00330b3701dcb0661db5774a4b0661db57000070000271700007876a2717b2ec7000004833b976003306f694976003306f601dcb000004833ba4b00330b37
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2614994264610282) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022202217866) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x661d00019cc3b5003300660d876a20000200000), (unpackWindows 15 4 5 0x5d976949767497694a5274a523ba5201dd2000ee92ecb94a4b74a4b3ba4b01dcb0000700000), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022202255661) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 3) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 3) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2614994264610282) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 3) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022202217866) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 4930295207
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c33230f34cfcd300c80c0d303343f00000003300000c4cccd
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 4949503207
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3230cc8cfcd33334c3cd300c833310fcc40031000000300030c4c0cd
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fcf3cf33f3cffcf3333cfccf3033003c80ccecf0cf30f3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 4981503207
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc73c310ccc40c31cff0000310f0c733c000f0033c00f30000000c30330c0cf3003fc0
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c8cf32003c8cc3233f34c03230cc8cccd33c34c0cd30c343f31cfcc4030d03c34c3cd
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccccf3033cf0ccc3fe033f8ccfe33ff800fe30cf8cf3e300f8ccf230fc8cff2330f8c0fe
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f3ccfccf3f3f0fccc3c3f0fcc33f3c0fcc03c3c0fcffcf30f3cf3cf33f30c03c330f
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 4949511207
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc8cc320ff34c0320ccc8cccd0cf340031000000c0030334cfcd
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cfcf3ff33ffccf0f33f3cf3c3303c3b3033cfccf33f3
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 4981511207
noncomputable def c600tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf033cc00cf000cc00000030c0cc3003cc0
noncomputable def c600tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303340f0d33c34030dcff00003100cc4c30d
noncomputable def c600tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c600tlll c600tllr
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c80f32003c83332cf0c80332cccc80c3203f34c0320cf343ccdcf33403cdccf343c32
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc33333cccccffe333f8c3fecc0cccf3e30cf80f3e300f8ccf230fc8cff200cf8c0fe
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f3ccfccf3f3f0fccc3c3f0fcc33f300f0ffcc300f3f3cc30f33c3cc3cf30cfcc330f
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c600t⟩
theorem c600tlll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlll.values = true := by
  decide +kernel
theorem c600tllr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tllr.values = true := by
  decide +kernel
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c600tlll c600tllr (by decide +kernel) c600tlll_closed c600tllr_closed
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 4933519207
noncomputable def c601tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd47400264740007e5f28162f4002647691d000991d3b31f97dd20000000228100000000400ecc00097483b30997dd200007e49281
noncomputable def c601tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18bd7e5f945a474997e51751d265f9450029f97e51400a265f94501d800264b4fd6265f92d3f59f97e4b58bd265f945
noncomputable def c601tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40237341) c601tlll c601tllr
noncomputable def c601tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d80001628000004538200012494e080004be5382000ff97e5d58bd0000382d475f97e514076012ebe101d92fbaf8751d0000382
noncomputable def c601tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa265f8ca62f4002632a91d00098cad4740026328fd6265f5ba000e975fac8003fdd7eb23f5800256e8fd67e5f5ba
noncomputable def c601tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31755021350) c601tlrl c601tlrr
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2825415686469) c601tll c601tlr
noncomputable def c601trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8e8e000120c0760132c7e01d92fcb1f97a3800048362f5f97e32a91d7e5f8caa474997e32b51d265f8ca0029f97e32b51d7e5f8ca
noncomputable def c601trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23a88000d2700012fca87fac58000d275ea2000349c003a65f61700012fc920c0038002617000ff92585c003fe5f617
noncomputable def c601trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088678019) c601trll c601trlr
noncomputable def c601trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5232fcbfad7a88132feb8ea204cbfafac5cbf2feb01fb2fb997fac58132feb01fb2fcbecc0004bf2fd301fa04b997c1488132feb
noncomputable def c601trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23a8cbf2d7feb172fcb5fc148cbf2d7f5ea32fcb5fd7a88132d7f8ea32fcbfafac58132d7f052204cb5fe3a88132d7f
noncomputable def c601trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625858977771) c601trrl c601trrr
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940781491) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1700041980106) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3f2fa65f97e404ca5f7012efc9200240010000), (unpackWindows 13 3 5 0xfdd47548e98bd00148ea2bd441489fac01d9d62c0038000), c601t⟩
theorem c601tlll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlll.values = true := by
  decide +kernel
theorem c601tllr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tllr.values = true := by
  decide +kernel
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40237341) c601tlll c601tllr (by decide +kernel) c601tlll_closed c601tllr_closed
theorem c601tlrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrl.values = true := by
  decide +kernel
theorem c601tlrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrr.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31755021350) c601tlrl c601tlrr (by decide +kernel) c601tlrl_closed c601tlrr_closed
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2825415686469) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trll.values = true := by
  decide +kernel
theorem c601trlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trlr.values = true := by
  decide +kernel
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088678019) c601trll c601trlr (by decide +kernel) c601trll_closed c601trlr_closed
theorem c601trrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrl.values = true := by
  decide +kernel
theorem c601trrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrr.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625858977771) c601trrl c601trrr (by decide +kernel) c601trrl_closed c601trrr_closed
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940781491) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1700041980106) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 4949519207
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd033c4000d3033400310000030000f00000f1
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e33cc800f200fc8cc3230f34cfcd300c8c332
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3300ccc3333ccccf303330c38cf0e000cf3c33
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 4965519207
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c00dccf033fc0000c73f00cc3033c00000033000ccc033cc0
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc8c3cd33f34c032303340ccd30c34cf0d00334cccd
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3300ccc3033cc0cc3c33330f8c33e003c803f2300f8cf3e
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f3ff30c03c3c0fcc3cf3cf3ccccc3f33cfccf33f3
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 4981519207
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd033c4030d3033400310000030c00f30000f1
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e33cc800f200fc8cc3230f34cfcd300c8c332
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3300ccc3333ccccc0c3330cf8cf3ecc0cf3c33
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 4930335327
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330330c03cc0fd300c800f2cc030003100000300030030003d
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 4930335527
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330330c03cc0fd300c800f2303f000310000033c0cc0f00f3d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 4936775207
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003100cc433c0ccf000031333003cc000000c0c0033033cc0
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3d33cf7033d30cf40f3dc0fc7003dcccc700f1c33c4033d
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0e30338cff230038c30e033c8ccf2300c800f2303c8c3f2
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccfccf3c3f0fcfc3f30cfcc03c330f3333b30330c03f330f
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 4939975207
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x99ea67400000022810001a988a0570c000999d62e004ced81cb80133b60000000004000004f53100000e04cf4e20b80133b60
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82e00003098077000058a01dd3d4d6298b80000c265c300000e080000045382a31699dbb04ee5a676ec15c1699dbb040004c45382
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943858605) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72e004cd7a994601335da751804cd76a14601335da62e13b768b9cb84edda2e75193b768ba1464edda2e01dd3b768ba0b84edda2e
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee5a67a84f000fa989c5e8c5800984f5c16002613cee580004833ba899d99d970a2676676860e000120c0038002717
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803043362422) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736860097070) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4cf499da7a981330013a9880010000), (unpackWindows 16 3 5 0x5c30b850eea519482e0e5c18b800ee8518ea319462e0b3b97462c0038000), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943858605) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803043362422) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736860097070) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 4943175207
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339600099d1000098da27407600098ad5e58002674400000022810000000040000046d1100000e04c6cc00005a22281
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72dc00028997960000a26ce580002898076000058a72dc0026744000004538200011114e0807646d158a
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698391169489) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb28000120d8b701315da3b16000120cec58133cba72f204cf2c979c8133cb2ce7204cf2c96e58133cba
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce72002593dcbc800964f5e72002593cec5a636747000e000985c003da226175b960025d1d8bc800964f
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1574642386051) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1699868785842) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x98da3688131001368880010000), (unpackWindows 13 3 5 0x67395e72e5e58bcb96e62dd9cb179600ec5b96762c0038000), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698391169489) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1574642386051) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1699868785842) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 4949575207
noncomputable def c610tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc003300ccc003c00000003000cc0033c00
noncomputable def c610tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf033cc00cf000cc00030030c0cc3003cc0
noncomputable def c610tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212736) c610tlll c610tllr
noncomputable def c610tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf40c3d330f4003dcff00003100cc4c03d
noncomputable def c610tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c8cffd300c8ccfd03cf4cf3d303f4c3fd
noncomputable def c610tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c610tlrl c610tlrr
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c610tll c610tlr
noncomputable def c610trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038c3f233fc80cf233cc800f2303c8ccf2
noncomputable def c610trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cccfcecc0ccccce30c38cf0e30338c3ce
noncomputable def c610trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c610trll c610trlr
noncomputable def c610trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c300fcc03f33f3cfccf30f3cf3cf3ff3
noncomputable def c610trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0f0cc3f330f0fc3f30cf
noncomputable def c610trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c610trrl c610trrr
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c610t⟩
theorem c610tlll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlll.values = true := by
  decide +kernel
theorem c610tllr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tllr.values = true := by
  decide +kernel
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212736) c610tlll c610tllr (by decide +kernel) c610tlll_closed c610tllr_closed
theorem c610tlrl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlrl.values = true := by
  decide +kernel
theorem c610tlrr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlrr.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c610tlrl c610tlrr (by decide +kernel) c610tlrl_closed c610tlrr_closed
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trll.values = true := by
  decide +kernel
theorem c610trlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trlr.values = true := by
  decide +kernel
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c610trll c610trlr (by decide +kernel) c610trll_closed c610trlr_closed
theorem c610trrl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trrl.values = true := by
  decide +kernel
theorem c610trrr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trrr.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c610trrl c610trrr (by decide +kernel) c610trrl_closed c610trrr_closed
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 4952775207
noncomputable def c611tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc403310ccc43c310c0c73031cf0c73fc0ccf003fc0cf3000000033003cc00cf000031
noncomputable def c611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c800f2303c8c332300c8cc3233cc8c3fd303f4ccfd03cf73f3100cf4c33d33cf4cffd
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c611tll c611tlr
noncomputable def c611trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfccf3c33ccccccfce33338c3cecc0ccc0ce33c3800ce33038c3f233fc8c00e30c380cce
noncomputable def c611trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcf33f33cfcfc3f330f0fc3f30cfcf03f300f0f03f3ff3cf3cf33f30c03c330f
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c611t⟩
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tll.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlr.values = true := by
  decide +kernel
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trl.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trr.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 4959175207
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf4c33d03cf40f31000c4033100cf43fc00cf0333c0cf3000000033003cc000f033fc0
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff2333c8c3f2303c8cf32003c80cf2330c8cffd300c8ccfd303f40cfd30ff4c332
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f33cf0cf30330f0cc333333f38ccce30f38cf0e33038c30e303383033
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcf33f33cfcfc3f330f0fc3f30cfcf03f300f0f03f3ff3cf3cf33f30c03c330f
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 4965575207
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf003cc0cf30330c00000330000c3000cc0
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f40f3d33cf4033d000c40331300f4c33d
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8c03e30cf8ccf2003c8c0f2033c8c3f2
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33f3f0fcc33f330f0c03f300f0cc3c3f0f
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c614M : Machine 4 := unpackMachine4 4975175207
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33100cf43fc0cff000031cf30033c0000000cc00f30333c0
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf230fc800f2303c80cf230ff4cffd03cf4cf3d303f4c032
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf3ccfcccffecc0cf30f3303f8ccfe300f8c33e33cf8c3fe
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfccc3c3f0f0c03f300f0cc3f3f0f
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 4981575207
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c8cf3d303f4c33d00cc4033d03cf733c0cf30033c00330000000c30330c00f3000031
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f3f0fcc33f330fcc03c330f0fc3f303330cf8cf3e30fc8c0f2033c8ccf2300f8300f
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 4984775207
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf10cfc730f100cc430f10f3c433c0ccf003cc0000000cc0cf3000031
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80cf2303f4c032003c8c33d03cf73ff103fc43ff100cf4cf3d
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff8cffe333f803fe30ff8c33e33cf8cff230fc80ff2300f8c0fe
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcf33c33cfccf3c3f0fcfc3c330f0c03f300fccc3f30cf
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 4991175207
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3100cf400310ff033fc000cc433c0ccf003cc0000000cc0cf3000fc0
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf230fc8c0f2300c800f2033c8c3fd03ff4c0fd03cf4cf3d00ff4cffd
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf30cfcf30f3cc0cc30f30f3ccccfe30ff8cf3e300f8c33e303f8cffe
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcfc3f30cfcf33c330fccc3c300f0ffcf3ff3cc03c3f0f
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 4949583207
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0fd333f4cffd030c433f1000000f00000c43ff1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f33f3cffcc300fcc0cf3c3333cc800f203f3b3f33
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 4981583207
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf31033c73fc003f003fc0000c73cc00cf0330c00000030c00f30333c0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80cf2303f4c032003c8c33d03cf733f1cf3c433f100cf4cf3d
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff8cffe333f803fe30ff8c33e33cf8cff200fc8c3f2300f8c0fe
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcc33c3ccfcf33c3f0fcfc3c330f0c03f300fccc3c30cf
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 4933591207
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf203f70fd0000031c0c7032
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c33
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 4949591207
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f40031030c4030000000f0003f000f300
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8c332003c8c032303f4ccfd30ff4cc32
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c621tll c621tlr
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3cf0cf3f33c300fcc3cf3cf30f03f3c33f333b30330033bc00ef303bc30ef033b3333
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 4965591207
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80fdc3f7032c0c403d0000c0000c703d
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb03e
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 4981591207
noncomputable def c623tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3f60bcea75d583f60b0674fd58ef60b0674fd585d97d00019d40000000000010000000cea75100000fd00019d4001d8b0674fd58
noncomputable def c623tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xef7b0ce9fa9ad01fb0ce9fa9ad3f7b0ce9fa9ad000ec000099ad000000000228100000d4ea22815d9760000999d000ecce9fa9ad
noncomputable def c623tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4211180246097240) c623tlll c623tllr
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xfdd3f53ec20000700133eb200007d3f53eb2b2fb000000ca60000006753a9e01fb000000ca6ec17606753aae000ec0000058a0000000045382000009d44538282ecb0033a9f53f7b0d4eba9adef7b0d4eba9ad000070033a9f55d97600000382000eccea7558a
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34844346919341) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb2ec700000483ef7b0cea755eaec176000195eaef7b00674f5ea01fb00674f5ea3f7b00674f5ea3f7b0cea755eaec1760033a7ceef7bd9d753ec23b1760033a7ce01fbd9d753ec23f7bdd3f53ec2ef7bdd3f53ec2000fd9d753ec23f7bd9d753ec282ecb00133eda
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x82ecb00000b6701d8b06753b57ef60b06753b573f7bdd4eba84fef7bdce9fa84f01fbdd4eba84fef7bdd4eba84f01fbdce9fa84f5d97d0000984f000fdce9fa84fef60b0033ab3f000070000261700007d4ea26173f60b0033ab3f000fd0000984f3f7bdce9fa84f
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32482837660803) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34900165344962) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x33ad4ebace9fa00019cea75067530674f00009d4ea20000200000), (unpackWindows 17 4 5 0xef7bd3f7bd01fbd5d97d000fd5d976ec176ef7b03f7b001fb0000ec82ecbef60b3f60b01d8b0000700000), c623t⟩
theorem c623tlll_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tlll.values = true := by
  decide +kernel
theorem c623tllr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tllr.values = true := by
  decide +kernel
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4211180246097240) c623tlll c623tllr (by decide +kernel) c623tlll_closed c623tllr_closed
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34844346919341) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 3) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32482837660803) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 3) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34900165344962) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 4949599207
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd03fc40c3d303f400310000033000fc0003f1
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce33cc800f203fc8cc3203ff4cffd300c8c332
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3cfccc00f3cc3cf3c3330f38cfcecc0cf3333
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3c0f0cf3f3ff3ccfcc0ff30ffcc300f
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 4981599207
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032003c80f3d303f40ffd000c403f10000033c00ff000ff1
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c33f303fcc300f33ffb3033303f8ccfe30ff80cf3
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 4997447327
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc300f003c800ce3033800310c0c4000c00000c000c0030c032
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 4997447527
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc4c032000c403310ccc7003c00cf00cc000000c0c033303033c
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f303380cce303c80cf2333c8ccce
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 5000695207
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc300f003c800ce30338000dc0034003100000c0000c0c4c032
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 5000775207
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf4c032cccc7003d00cf4003100cc40cc000000c0c0333003331
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f303380cce303c80cf2333c8ccce
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 5013455207
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf32003c8cc3203034c03230cc83f00000c4330000000030003c000c31
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f33f3cc3cf3cf3cffcf3c33ccccccfce33338c3cecc0cf3f33
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 5013463207
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032c0cc40c0d330340031000003300ccc000331
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3cc0ce303c80cf2333cb3033
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 5013471207
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c80c31030343f0000000330003c000031
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf38c0ce33338cf3200cc8c33203cc800f2
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c632tll c632tlr
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3ff30c03f33f3cf3cc33f30ffcf30f3cfccc30f3cf0cc0fce33f3b3033ccccc3cf3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 5013479207
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f233034c032003c80031000003300ccc000c0d
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c0333333c8c0cecc0cf0333
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 5013495207
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c0d300c83f00000003300000c4cc32
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f3333f3b3033cf0cf30f3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 5013503207
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c0d300c83f00000003300000c4cc32
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f3333f3b3033cf0cf30f3
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 5013511207
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ce003c800ce30cc8c032330c8cf32030340031030c433000000003000fc000032
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff3ccccc3c33cf0cc303330f38cfcecc0cf3f33
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 5013519207
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c0d300c83f00000003300000c4cc32
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fcf3cf33f3cffcf3333cfccf303333f380033cf0cf30f3
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 5013535207
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c0cecc0cc0c3d000003300000c4c032
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 5013543207
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc800f2330c80c3d300c8c3320ccc40031030c433000000003000fc003f31
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff3ccccf3033cf0ccc3ce03338ccce33f3b3f33
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 5013559207
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303380cce33cc8cc3230cc800f2030f40031030c433000000003000fc00c032
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff30fccc3333ccccf303330f38cfcecf0cf3f33
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 5013575207
noncomputable def c641tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc0033003cc00c3033f000030330c0ccc033c000cc0330000000030000f0003f00
noncomputable def c641tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c80cf233cc8cc3230cc800f230cf4cc3d00cf4c03d00cc4003d030f4c032
noncomputable def c641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c641tll c641tlr
noncomputable def c641trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3ccccf3f33cc0ccc3ce33f3b3c3330338c30e33c38c00e30fc8cff233038ccce
noncomputable def c641trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc33c3f0fcfc3f3ccf0cc3c3c0fcf03c300fccfcf3ff3cc03f330f
noncomputable def c641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c641trl c641trr
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c641t⟩
theorem c641tll_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tll.values = true := by
  decide +kernel
theorem c641tlr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tlr.values = true := by
  decide +kernel
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c641tll c641tlr (by decide +kernel) c641tll_closed c641tlr_closed
theorem c641trl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641trl.values = true := by
  decide +kernel
theorem c641trr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641trr.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c641trl c641trr (by decide +kernel) c641trl_closed c641trr_closed
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 5013583207
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf40031003c433000000030000f0003f00
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303803f230038cf32300c8cc3230cc800f2
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf3033cf0ccc3ce33c38c0ce33338cfce
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 5013591207
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c3d300c83f00000003300000c4cc32
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f3333f3b3033cf0cf30f3
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 5013599207
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f40031000f433000000030000f0003f00
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38c00e3303800f2330c8c33233cc803f2
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccf3c33ccccccfce30338ccce30f3b3033
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 5016647207
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2300c800f2303c8333100000003100cc73331
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3033303380cce33338300f
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 5045455207
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9aea47407726ba935eba400655a3ae901355683ba400655a00000002281002404d55a0ee68019d58eb9a0067560ee68135d58000000004000038135d38eb9a04d7560ee90135568
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114e080005551382ef5c0caa324077032a8c93f5c0caa325cdb00003823f5c9aaa32400026aa8c901dc9aaa324fd7033a935ef5c9aea4d4077033a935ef5c0cea4d7bd726aa8c9
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088546384181) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9547ae807ee551eba3f7b5547ae8003d551eba01fb5547aebbded551ebaef5c0065aabbd701356aa3f5c0065aa807701356aa736c0026a79cdb0000ca63f5c04d5aa80770009ab6
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeb9a0026d5fae68000b67ef7a0ca9d1c07e832a7473f7a0ca9d1cee68009b573f7a9aa9d1c003a6aa74701fa9aa9d1cee68000483ef7b9547ae9b638000483000e0009c5fbdea6aa747
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090625281722) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820938) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6409a832a4d5400240010000), (unpackWindows 11 3 5 0x1def4fde80fd736ddeb8fd700eeeb9a77340038000), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088546384181) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090625281722) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820938) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 5045463207
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c33cf03fc8c0fecc0cc0f0d300c800310000033c000fc400f2
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 5045471207
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c30cf303f803f2300fb3033300c8030d03c3433c00000030c0000c400f2
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 5045479207
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c33cf303fb303300fccc032003c800310000033c003c340ff2
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 5045495207
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8cf320ff000031000000c000cf000f0d
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c33333f8cffecc0cf3f33
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 5045503207
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8cf32000c40c310000033c00ff000f0d
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c33333f8cffecc0cf3f33
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 5045519207
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f8cc3233cc800f2000c40f0d0000033c00ff00c032
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c3333ffb3033030cf3f33
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 5045535207
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c0fecc0cc0f3d0000033c0000c4c032
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 5045543207
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf73ff100cf733f10c3c730f10cfc43ff1
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe33fc8c03e303f80cf233cf4c032003c8c3f2
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c300f03ff8cffecc0cc3f0f
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 5045551207
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0323fcf7ff3d03cf4f33dfccf43f3d000c4f3c0fcf03f0c000000f0c00cf00333d
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cf0c03fc0fecc0cff00ff00f8f3f2fcfcbf0f2003c8f0f20cfc8c0fe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 5045559207
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc800f2033c8cf3d00cf4c33d03cf4c032
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f333ffb30330c3ccc3fe300f8c0fe00ff80ffe
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c300fccfcc3ff3cffcc3f0f
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 5045575207
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c8cf3d300c8c33d00cc4033d03cf733c0cf30033c00330000000c30330c00f3000031
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f3f0fcc33f330fcc03c330f0fc3f303333cf8c0fe300f80cf2333c8c3f230cf8300f
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 5045583207
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032033c4033d03cf433c00000030c00f3000031
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccfcc0cc300f0c33ccf3e00fc8c03e30cf8c0fe
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 5045591207
noncomputable def c659tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfb726788addedc99e22b40000002281000099e227407726788addb9604cf140ee58017c50000000004000038133c303b9604cf1436e58017c50
noncomputable def c659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3cf11dba01f73c476e9cba000999e72e80002e9807600099ae00000114e080004f113823edc0be22b77b702f88ad72e80000e08076000058a
noncomputable def c659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31946934445) c659tll c659tlr
noncomputable def c659trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37b700175e25d0e000120cfb701335e2dedc04cd788fb700175e23ef77c476eb7bddf11dbadef73c476e8003df11dba01f77c476e807701335e2
noncomputable def c659trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36e58009a4fdb96000297cfbd82f8747def60be1d1cee58009a4f3ef699e1d1f7bda678747000e000985c003a67874701f699e1d1c07d82f8747
noncomputable def c659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088678019) c659trl c659trr
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081743580602) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xbe133c0017026600240010000), (unpackWindows 12 3 5 0xdef67dec07db974dedc7db807700ecdb96772c0038000), c659t⟩
theorem c659tll_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tll.values = true := by
  decide +kernel
theorem c659tlr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tlr.values = true := by
  decide +kernel
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31946934445) c659tll c659tlr (by decide +kernel) c659tll_closed c659tlr_closed
theorem c659trl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trl.values = true := by
  decide +kernel
theorem c659trr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trr.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088678019) c659trl c659trr (by decide +kernel) c659trl_closed c659trr_closed
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081743580602) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 5045599207
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf200cf40f3d300c833c00000030c00f3000031
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf033cc300f0c33cc0fe300f8c33e33cfb3033
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 5048647207
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c300f0cf3ccffe30ff80ffecc0cc0ff2300c800f203fc40000000c433f10ffc4c0fe
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 5061447207
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf303c00e30cfc0f33c80f2c3cb0310000031c0cbcf2
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 5077447207
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc332003c8c032030c43c31330c8c300000c4cc0000000c00000c003031
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccf30f3c3c0fcc3cc300f3033f3033cf0cc00cec303b030ec033b3333
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 5080647207
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf303c00e30cfc0f33c80f2c3cb0310000031c0cbcf2
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 5093455207
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb00dc0cb0310000c0000c400d
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033cc3333cbcf200f8c0f
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 5093503207
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f2303cbc032c0034c032003c8c031f00c40031000003000c00c4000d
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cfcc03cf00ffc03f003ecc0ccf0f20c3cb30f2fc3c8300f
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 5093591207
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03dc0cb0310000c0000c403d
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033cc3333cbcf200f8c0f
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c668M : Machine 4 := unpackMachine4 5109455207
noncomputable def c668tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x238d035d7a15de681e340d01d78f79a238d034075e3de681e340d75e85779a0d68d68000075e600000000000000800000001d7a15c2000001d000001d798001d034075e3de68
noncomputable def c668tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x78e341d78f794350000007a15c21404000741d78f794350078d075e3de50d638d051d7a15ca781e341401d78f29e238d050075e3ca781e341475e85729e0000000000008501
noncomputable def c668tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8168273860610680) c668tlll c668tllr
noncomputable def c668tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1e341e857293510078d075e3ca4d4478e341d78f293518e38d075e3ca4d4400001c001d7a1410078d07a15de50d478e341e857794358e38d07a15de50d4000741d78f29351
noncomputable def c668tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d7a15c78000740000000d0a0001d075e85734280000000002147028e38d07a15ca4d45035a34001d7a16935a35a0000001c0800000215c214702
noncomputable def c668tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 544429910650950481) c668tlrl c668tlrr
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2562042539208578101) c668tll c668tlr
noncomputable def c668trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x78de3ca4e3428e38d075e85734aa340d68075e8573600000778f2938d0a38e340075e3cd2a68d698000000749801e340075e3cd2a1e38d001d78f34a878e341d7a15cd2a
noncomputable def c668trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d035a00075e3e1a38e38e15ca4e3428d035a00001d35e801e38e15ca4e3421e38e378f2938d0a38e38de3ca4e3420001e38572938d0878e38e15ca4e342
noncomputable def c668trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506776452653890) c668trll c668trlr
noncomputable def c668trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x78dd78f2904f0001d000000960dc78d034001d79a3f8e340d00075e68fc00001de8570901768d687000000240c01d034000000903000007000002405cd68d6800002581f
noncomputable def c668trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x40d68d00000069dc01d034075e85a5f8e340d01d7a1697c78e38de8572904f1e38e375e3ca413e38e38dd78f2904f0078e37a15ca413e38e38de8572904f
noncomputable def c668trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506773169410127) c668trrl c668trrr
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2540266035112021894) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8169371394383142) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x1d7a100075e00001d75e85701d78f7a15ca75e3ca7a15c2000002000000), (unpackWindows 16 4 6 0x8e38e31e38e30078e30001e335a35a8d035a8e38d01e38d00078d00001d040d68d8e340d1e340d00740d000007000000), c668t⟩
theorem c668tlll_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlll.values = true := by
  decide +kernel
theorem c668tllr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tllr.values = true := by
  decide +kernel
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8168273860610680) c668tlll c668tllr (by decide +kernel) c668tlll_closed c668tllr_closed
theorem c668tlrl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlrl.values = true := by
  decide +kernel
theorem c668tlrr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlrr.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 544429910650950481) c668tlrl c668tlrr (by decide +kernel) c668tlrl_closed c668tlrr_closed
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2562042539208578101) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trll_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trll.values = true := by
  decide +kernel
theorem c668trlr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trlr.values = true := by
  decide +kernel
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506776452653890) c668trll c668trlr (by decide +kernel) c668trll_closed c668trlr_closed
theorem c668trrl_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trrl.values = true := by
  decide +kernel
theorem c668trrr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trrr.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506773169410127) c668trrl c668trrr (by decide +kernel) c668trrl_closed c668trrr_closed
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 3) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2540266035112021894) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 3) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8169371394383142) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 5109463207
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333103cc400310cf0333c00ccc43cc0cf30030c000000c0c0cc30003c0
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f203c34cf0d300cb03f100c370cf1c03c40cf100fc4c30d
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c669tll c669tlr
noncomputable def c669trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfecc0ccc0fe30cf8cf3e033f8cff2c00f8c3f2333c803f203fc8c03e
noncomputable def c669trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3f33cfcc33c3ccfcf33f3f0f3033f330fcc03c330f0fc3c30cf
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trl.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trr.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 5109471207
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd7662281000eece9ba82d8420bcebb3d583ba0bcebb3d587420bcebb3d58000000000228101dcb0674dd587420b0674dd58000ee00019d50000000000010000000cebb31005d97600019d508420b0674dd58
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xee0000058a000eecebb358a000000004538282ecb0033aed95d9760000038200000ecc4538274210d767a82d84210d767a82d01dd0d767a82d74210ce9ba82d84210ce9ba82d3ba10d767a82d000070033aeb9
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1049006278682669) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x84176000195ea3b9760033a6f684210cebb35ea3ba10cebb35ea74210cebb35ea74176000195ea01dd00674d5ea742100674d5ea741760675d9ae01dd400000ca6b2ed400000ca6841760675d9ae842100674d5ea
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8420b0675db4f82ecb00000b678420b0033ab3701dcb0675db4f7420b0675db4f5d97600009a1f000ee00009a2f0000700002717b2ec70000048301dcb0000048300007d76627173ba0b0033ab37
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2323774879016694) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 108386718) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x675d0033a00019cebb30674dd76620000200000), (unpackWindows 15 4 5 0x5d976841767417684210742103ba1001dd0000ee82ecb8420b7420b3ba0b01dcb0000700000), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1049006278682669) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 3) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 3) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 3) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2323774879016694) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 3) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 108386718) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 5109479207
noncomputable def c671tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033cc000f0330c000000c0c00c3003cc0
noncomputable def c671tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc43331cccc73fc003f00cfc00ff000031
noncomputable def c671tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c671tlll c671tllr
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf8c03e30cf8cff2333c8c3f2c00f8c0f2300c800f203c373f3100c34c30d33c340cf2
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c671tll c671tlr
noncomputable def c671trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff80ffec3ffb03fe033f8ccfe00ff8c3fe
noncomputable def c671trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf03f330fcf0cf3003cf00f3033cc03f3
noncomputable def c671trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c671trll c671trlr
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3c0fcf33f3f3ccf3033f30cfccf3c3f0f0cc3f330f0c03ccff30ffcf3ff3cc03f3f0f
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c671t⟩
theorem c671tlll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlll.values = true := by
  decide +kernel
theorem c671tllr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tllr.values = true := by
  decide +kernel
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c671tlll c671tllr (by decide +kernel) c671tlll_closed c671tllr_closed
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trll.values = true := by
  decide +kernel
theorem c671trlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trlr.values = true := by
  decide +kernel
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c671trll c671trlr (by decide +kernel) c671trll_closed c671trlr_closed
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 5109495207
noncomputable def c672tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33300c0c00c30330c0030003c00000003000cc0033c00
noncomputable def c672tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3133f003fc0cff0033c0cf30003c030f0333c0
noncomputable def c672tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c672tlll c672tllr
noncomputable def c672tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c34030d30c340f0dcfcc4000dcccc40f310fcc4c00d
noncomputable def c672tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff2033c8ccf230fc800f2330c8c33233cc8c0f2
noncomputable def c672tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c672tlrl c672tlrr
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c672tll c672tlr
noncomputable def c672trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f8cf3ec03f8c0fec0cf8c33e300fb0c3e330fb0f3e
noncomputable def c672trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33cc0cf3c33ccccf0ffe333fb03fe30ff8cffe
noncomputable def c672trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c672trll c672trlr
noncomputable def c672trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f03f3c0f0cc3c300fcf3cf33f3cffcf300f
noncomputable def c672trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf30f3f33cf33f3ccccfcfc3cc0cfcc33f3ccf
noncomputable def c672trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c672trrl c672trrr
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c672t⟩
theorem c672tlll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlll.values = true := by
  decide +kernel
theorem c672tllr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tllr.values = true := by
  decide +kernel
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c672tlll c672tllr (by decide +kernel) c672tlll_closed c672tllr_closed
theorem c672tlrl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlrl.values = true := by
  decide +kernel
theorem c672tlrr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlrr.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c672tlrl c672tlrr (by decide +kernel) c672tlrl_closed c672tlrr_closed
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trll.values = true := by
  decide +kernel
theorem c672trlr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trlr.values = true := by
  decide +kernel
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c672trll c672trlr (by decide +kernel) c672trll_closed c672trlr_closed
theorem c672trrl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trrl.values = true := by
  decide +kernel
theorem c672trrr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trrr.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c672trrl c672trrr (by decide +kernel) c672trrl_closed c672trrr_closed
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 5109503207
noncomputable def c673tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c00f3033cc000f0330c000000c0c00c300ccc0
noncomputable def c673tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331030c43c31cf0c73fc0ccf00cfc00ff000031
noncomputable def c673tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c673tlll c673tllr
noncomputable def c673tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3203c34cf0d300c8030d03cc43f31cfcc4c30d
noncomputable def c673tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e30fc8cff2c00f80cf233cc800f2303c8ccf2
noncomputable def c673tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c673tlrl c673tlrr
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c673tll c673tlr
noncomputable def c673trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe003fb00fe303fb0f3e330fb033e30cf8cf3e
noncomputable def c673trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33cc0cf3c33ccccf0ffe333fb03fe30ff8cffe
noncomputable def c673trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c673trll c673trlr
noncomputable def c673trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f03f3c0f0cc3c300fcf3cf33f3cffcf300f
noncomputable def c673trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf30f3f33cf33f3ccccfcfc3cc0cfcc33f3ccf
noncomputable def c673trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c673trrl c673trrr
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199742) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c673t⟩
theorem c673tlll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlll.values = true := by
  decide +kernel
theorem c673tllr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tllr.values = true := by
  decide +kernel
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c673tlll c673tllr (by decide +kernel) c673tlll_closed c673tllr_closed
theorem c673tlrl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlrl.values = true := by
  decide +kernel
theorem c673tlrr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlrr.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c673tlrl c673tlrr (by decide +kernel) c673tlrl_closed c673tlrr_closed
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trll.values = true := by
  decide +kernel
theorem c673trlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trlr.values = true := by
  decide +kernel
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c673trll c673trlr (by decide +kernel) c673trll_closed c673trlr_closed
theorem c673trrl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trrl.values = true := by
  decide +kernel
theorem c673trrr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trrr.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c673trrl c673trrr (by decide +kernel) c673trrl_closed c673trrr_closed
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199742) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 5109511207
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3310ccc733c000f0033c0000c40cc00f30030c000000c0c0cc3033cc0
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80cf20f0cb3c32003c8cf0d300c8c30d03cc4030d03c340c32
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccccf333033f8ccfecc0ccc33e03cf8c03e30fcb003e00cf8cf3e
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf3033f30cf0333f330f0fc3f300f3fccc300f0cc3f3f0f
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 5109519207
noncomputable def c675tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f003cc0cf30003c00c30330c00000000c030300ccc0
noncomputable def c675tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc43331cccc40f31cff000031ccf00cfc00ff000331
noncomputable def c675tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c675tlll c675tllr
noncomputable def c675tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c8c33233cc800f233c34c03200c34c30d03c34cc32
noncomputable def c675tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3e300f80c3ec30f8003e333c8c3f233fcb003e
noncomputable def c675tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c675tlrl c675tlrr
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c675tll c675tlr
noncomputable def c675trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffb0cfe333fb03fec03f8c0fe30cfb0f3e33cf80cfe
noncomputable def c675trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf3f33003cf30f30f0cf3c3333ffb3033030cf3333
noncomputable def c675trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c675trll c675trlr
noncomputable def c675trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3c0f0cc3f330f0c03f300fccfcc0ff3cffcc3c0f
noncomputable def c675trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf30f3f33cf33f3ccccf0033cc0cfcc33f3ccf
noncomputable def c675trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c675trrl c675trrr
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c675t⟩
theorem c675tlll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlll.values = true := by
  decide +kernel
theorem c675tllr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tllr.values = true := by
  decide +kernel
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c675tlll c675tllr (by decide +kernel) c675tlll_closed c675tllr_closed
theorem c675tlrl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlrl.values = true := by
  decide +kernel
theorem c675tlrr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlrr.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c675tlrl c675tlrr (by decide +kernel) c675tlrl_closed c675tlrr_closed
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trll.values = true := by
  decide +kernel
theorem c675trlr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trlr.values = true := by
  decide +kernel
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c675trll c675trlr (by decide +kernel) c675trll_closed c675trlr_closed
theorem c675trrl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trrl.values = true := by
  decide +kernel
theorem c675trrr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trrr.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c675trrl c675trrr (by decide +kernel) c675trrl_closed c675trrr_closed
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 5109535207
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c0cf30003c00cf0330c000000c0c00c3003cc0
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf203cf4cf3d300c8033d0ccc7333103cc4c33d
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfe30cf8cf3e033fb003e033c8ccf230fc8c03e
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcfc3cc0cfcc33f330f0c03f300f0cc3c3f0f
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 5109543207
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc433310ff0333c003f033fc000f003cc0cf30030c000000c0c0cc30033c0
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf4c03230cf73ff100cf40f3dccfc73cf10cfc730f103cc430f10f3c43ff1
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff8c3fe033f8cf3e303f8ccfe300f8cff2c00f8ccf2303c80cf230fc8c33e
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3f30cfcfc3cc0cfcf33c330fccc3c300f33ffb3033cc03c3f0f
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 5109551207
noncomputable def c678tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd7662281000eece9ba8ad8c62bcebb3d583ba2bcebb3d587462bcebb3d58000000000228101dcb0674dd587462b0674dd58000ee00019d50000000000010000000cebb31005d97600019d508c62b0674dd58
noncomputable def c678tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xee0000058a000eecebb358a00000000453828aecb0033aed95d9760000038200000ecc4538274631d767a8ad8c631d767a8ad01dd1d767a8ad74631ce9ba8ad8c631ce9ba8ad3ba31d767a8ad000070033aeb9
noncomputable def c678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1049148012603565) c678tll c678tlr
noncomputable def c678trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8c576000195ea3b9760033a6f68c631cebb35ea3ba31cebb35ea74631cebb35ea74576000195ea01dd10674d5ea746310674d5ea745760675d9ae01dd400000ca6b2ed400000ca68c5760675d9ae8c6310674d5ea
noncomputable def c678trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8c62b0675db4f8aecb00000b678c62b0033ab3701dcb0675db4f7462b0675db4f5d97600009a1f000ee00009a2f0000700002717b2ec70000048301dcb0000048300007d76627173ba2b0033ab37
noncomputable def c678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2468910413883126) c678trl c678trr
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 108386718) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x675d0033a00019cebb30674dd76620000200000), (unpackWindows 15 4 5 0x5d9768c576745768c631746313ba3101dd1000ee8aecb8c62b7462b3ba2b01dcb0000700000), c678t⟩
theorem c678tll_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tll.values = true := by
  decide +kernel
theorem c678tlr_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tlr.values = true := by
  decide +kernel
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1049148012603565) c678tll c678tlr (by decide +kernel) c678tll_closed c678tlr_closed
theorem c678trl_closed : every (GhostNGram.checkLocal c678M c678S 3) c678trl.values = true := by
  decide +kernel
theorem c678trr_closed : every (GhostNGram.checkLocal c678M c678S 3) c678trr.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 3) c678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2468910413883126) c678trl c678trr (by decide +kernel) c678trl_closed c678trr_closed
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 3) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 108386718) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 5109559207
noncomputable def c679tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f033cc000f0330c000000c0c00c3003cc0
noncomputable def c679tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc400310ccc43fc0ccf000fc033f033fc0
noncomputable def c679tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c679tlll c679tllr
noncomputable def c679tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8cf3d300c8c33d0fcc73f3100cf40f3d
noncomputable def c679tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8c03e30cf8cff2033c8ccf230fcb003e
noncomputable def c679tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c679tlrl c679tlrr
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c679tll c679tlr
noncomputable def c679trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ffb0cfec03f8c0fe033f8ccfe
noncomputable def c679trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc3cf3cf3cc30f3c3ff8cffecc0cf30f3
noncomputable def c679trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c679trll c679trlr
noncomputable def c679trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3f330f0fc3f300f0ffcf3ff30c03c330f
noncomputable def c679trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3c0fcf33f3cc3cfcc33f3ccf00f3f33cf
noncomputable def c679trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c679trrl c679trrr
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c679t⟩
theorem c679tlll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlll.values = true := by
  decide +kernel
theorem c679tllr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tllr.values = true := by
  decide +kernel
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c679tlll c679tllr (by decide +kernel) c679tlll_closed c679tllr_closed
theorem c679tlrl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlrl.values = true := by
  decide +kernel
theorem c679tlrr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlrr.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c679tlrl c679tlrr (by decide +kernel) c679tlrl_closed c679tlrr_closed
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trll.values = true := by
  decide +kernel
theorem c679trlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trlr.values = true := by
  decide +kernel
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c679trll c679trlr (by decide +kernel) c679trll_closed c679trlr_closed
theorem c679trrl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trrl.values = true := by
  decide +kernel
theorem c679trrr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trrr.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c679trrl c679trrr (by decide +kernel) c679trrl_closed c679trrr_closed
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 5109575207
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf033cc000f0033c0cc3000cc000000c0c00c3003cc0
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03230cf40f3d33cf40f3100cc43331cccc4033d
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f8c33e33cf80cfe30fcb003e303c80cf2333c8c03e
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcfc3cc0cfcc33f330f0c03f300f0cc3c3f0f
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 5109583207
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0000c40fc00cf0333c00ff003cc0cf30030c000000c0c0cc30003c0
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2033c8c03203cf4cf3d003cb3cf100cf40cf1cccc40f310f3c4c33d
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fe33ff8ccfe303f80cfe00ff8c03e30cf8cff200fc8c3f2c00f8cf3e
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3ccf0c33f30cfcf33c3f0fcfc3c330f0c03f300fccc3cc0cf
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 5109591207
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x785071f55c4cb4786141b70d7132d8618506dc35c4cb4000739b70d7132d0000000000021404000001c7d5085010078506dc35c4cb478502db71f55c601e140b01b70d718218502c06dc35c602d82d800001b71600000000000002000000006dc7d5080000073800006dc5800738b01b70d718218502db71f55c60
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1e185c35c4e14200000770d71384e8000785c35c4e14260b6160000006c9800000006dc7d51e0073960000006c9a140b6006dc7d52e0001ce0000002c280000000002147020000007d50851c0902d82c001b71f6186185071f55c4cb400001c001b71f392d82d80000001c08000739b71f54b0a
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 542142917739221805) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1ce2c0000009038502d80006dc35f982d81c0000009038502d800001b2dc8786141b71f54b728618506dc7d52dc8738b60001b70d7e1e185001b70d2dca186185f55c4e14200785001b70d2dc801e185f55c4e14286186170d7138508000785f55c4e1421e18617d5713850a18614006dc34b72
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x102d82c00000186f00738b01b71f615e18502c06dc7d8571e186171f55c413e186185b70d7104f00786171f55c413e186185c7d57104f0078616dc35c413e18502c001b718370001e16dc35c413c00073800002562f00000771f542385cb60b6000002561f1e140b0006dc60dc786185b70d7104f
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924145384983) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 542147589462876482) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x1b71f0006dc71f55c6dc35c00001b6dc7d501b70d71f542000002000000), (unpackWindows 16 4 6 0x8618611e18610078610001e12d82d88502d88618501e18500078500001ce40b60b86140b1e140b00738b000007000000), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 542142917739221805) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 3) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 3) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 3) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924145384983) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 3) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 542147589462876482) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 5109599207
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33331000c433310ff0033c0ccf033fc000f003cc0cf30030c000000c0c0cc300c3c0
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcb003e333c8c0f2033c8c3f2300c80f3d33cf4033d0fcc73f3130cf400f2
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf3cf3cc0ccc3fe33ff80cf3c33f8c0fe033f800fe30cf8cf3ec03f8ccfe
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcf00f3f30cfcf33cc3cfcfc3f330f0fc3f300f03fcc300f0cc3cc0cf
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 5112695207
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff13ffc4ccf13f3c4f3f1030c4c0f1000000f00000c4f0f1
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3ec3cfb003ef00fb0c3e003c833f2300c8cc3233cc83ff2
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c33cfccfcffe0fffb3033f0ff833fef03fbccfec0ffb0ffe
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cfccf3cf3ccfcf3033cf0cfcffcc300f0f03ccccf
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
