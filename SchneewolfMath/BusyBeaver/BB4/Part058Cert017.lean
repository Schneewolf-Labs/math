import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1956M : Machine 4 := unpackMachine4 6046709207
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33f33b0ce333b03330c8c3df0f40310003c00c0c40ce
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3f0f333cff33ccccf3303cfcf3
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 9886709207
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033833333ccc3d0003c0000c4c32
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 12446709207
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333bcce3ccbf3d30c80cef0f403130f7f000003c00f300f3d
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3ff3333cc33330cfc333ccfcf3
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 16286709207
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4c32f0c4cf10003c0000c7cf1
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ccccf30338ccef338c3f
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 18846709207
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c320338c3d0003c0000c7c3d
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf3f0cc33333cfc3f
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 22686709207
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3ce0cccff330c8cfd3ff40310003c0030f40ce
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 25246709207
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3fcfc3ff3fccf3033833330f4000f00003130c83f3
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 1054709267
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000a2956b700028a500000008a0693580027444d260009d1000030e22815ad60009d100004587100015228b28716e480001000000000040005480001009b9200004026b58002744
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x134980515ba000028b0e0e6b580515ba2a6801466c96b580515baa4d601456ea937000048a000b161d2296b7000048aa4dc000a294002800048a9adc00012280000051616
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660463814821) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x511459161c0010000), (unpackWindows 11 3 5 0x54d1349d26e9adcb5ba935cd6b5ad602a40028000), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660463814821) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 1054709287
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc4303d3cc30ff0c000c4f3c03ff00f0c000000f00003300f00c
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fcfcff300ccfc0f3f33cc00ce0333830f20fcf430320f3cbc033
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 1054709327
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0030c0cf0300c00003c00fc03cc0
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccf20338c320cc4c3d3cf4f32
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 1054709347
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccf20338c3230f4f3d3cc8031f033f0c0300000f003f00f300331
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 1054709527
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f3f3c33f3cc00f03f000003c000303fc0
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccf3233c8ff230f4f3dfff00310cc4c32
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 1054709547
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfc0303cc00003c00fc03fc0
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccccf23fc80ce3ff4c3230f4f3d33f4f32
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 2398709207
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0ce0cccc0e30c8f323c38c3d00c40f1fc00000f000300f300f3d
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 6238709207
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccf0e3cc8c0e0338f3d03c4c3df300000f003f0000c4c32
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 8798709207
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03383333038c323cc8f0e30f403103c7f000003c00f300f3d
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 10078709207
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03383333038c323cc8f0e30f403103c7f000003c00f300f3d
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 12638709207
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccf0e3cc8c0e0338f3d03c4c3df300000f003f0000c4c32
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 17758709207
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03383333038c323cc8f0e30f403103c7f000003c00f300f3d
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 22878709207
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03383333038c323cc8f0e30f403103c7f000003c00f300f3d
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 25438709207
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03c43f130f7cc00003c00fc00031
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ccc0f300fc0ce3cc8c0e3c38cce
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 1182709267
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad800029adab60000a6b40000002281b55a000a130f6a800284c000a000a6b40038a6eb246b5a000a131b058000100000000004000558000100ac160000402ad6800284c
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3daa014db080000a6e4836b5a014db0aad680536c2b55a014db0ad58000058a0000014dc59ad8000058a00013724e08002800058aab60000162807b0053aba
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115998783917) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629b80010000), (unpackWindows 11 3 5 0x3d8f6adab0ab60d6c2d56d5ad6b5a001c0028000), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115998783917) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 1182709327
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303c80ce30c8c3d3cf4f323c3000c3033f000003c00f300031
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 1182709347
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303c80ce30c8c3d3cf4f3200c4c0c3c33f000003c00f30003d
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 1182709367
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0ce00cc0f230c8f320038c3d3c30031f300000f003f003030f3d
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 1182709427
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383333cc8f3d30c80f200c4c3c3cf3f000003c00f300c3d
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 1182709527
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f03c0ff03f000003c00f300c3c
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0ccccf23cc80f23fc8c3d3cf40313ff3ffc0cc4c32
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 1182709547
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3c33f0ffcf303fc00003c00fc00c3c
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303c83f20338c323cf40fd0ff4f32
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 1182709567
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383333cc8f3d30c80f200c4c3c3cf3f000003c00f300c3d
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1246709207
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30338c323cc833330f7fc000c7f000003c00f300f3d
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1061109287
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc03030f0c3303cc00003c00fc00fc0
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33cc80f20cf4f3d30c80fe
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 7717109387
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3203f80310003c003030c3d
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 7717109587
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f80cf30c8c3d3cf4f323cf3cc030f03000003c00fc00031
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 40309207
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c80fe00c4000f000c3d
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 43509207
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe30fbc3e03fbc3d30c80310003c0030f7c32
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 1326709207
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3f8c0f03f8c32f0c8cfe30f4c31f0c7c00000300000c7c3d
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 2606709207
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80fec3fb0310003c0000c4c3d
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 3886709527
noncomputable def c1993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f0f3cff033c03f00c3cf303f003303c000000c003c003c0
noncomputable def c1993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7031fff00310cc43fccff0cfc03f30fcf3f0ffc
noncomputable def c1993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1993tll c1993tlr
noncomputable def c1993trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3203c8c32fcf7032ccc833dccf4c3d00f703df0f4f3d
noncomputable def c1993trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3cc0f33fbcfef03fff203fb3f233cbcf23fcb0fe
noncomputable def c1993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1993trl c1993trr
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tll_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tll.values = true := by
  decide +kernel
theorem c1993tlr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tlr.values = true := by
  decide +kernel
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1993tll c1993tlr (by decide +kernel) c1993tll_closed c1993tlr_closed
theorem c1993trl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trl.values = true := by
  decide +kernel
theorem c1993trr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trr.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1993trl c1993trr (by decide +kernel) c1993trl_closed c1993trr_closed
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 5230709207
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3fb003c0c4c3d0003c0000c4c32
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 5294709207
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3fb003c0c4c3d0003c0000c4c32
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 5422709207
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003303c0fec3f8003c0c4c3d0003c0000c4c32
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 5614709207
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00cc0f33fbc3203fbcfef0f7c3130f40310003c0030c4c32
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 5678709207
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec00cc3d0003c0000c4c32
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 5742709207
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c003c00cc0330f4c320003c0000c40fe
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 5934709207
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033303ccfe03fb0fef3f8c3230f7c3dc0c4000f00003130c7c32
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 5998709207
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3fb033c0c4c3d0003c0000c4c32
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 6062709207
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303f03333fbcfe30cc0fef0f4c32c0c4000f00003130f70fe
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 6254709207
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e30c8c3e33f4c3df0f7cfd33c40f1c3c40310003c00c0c7cf1
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03f033f0ccc0ffffb3fe3ffbcfec3f8cfe0ff8033
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 6382709207
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf303c0cf0fcc0f333cc00f00ccc3203f80310003c0030f7033
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 10350709207
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4c3200c4c310003000f003c31
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f300fc03303ccfe30fbc3e03fbcfe
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 10414709207
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0fc0f80fec3f8c3d30c80310003c00c0c403e
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 10542709207
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f000c0fec3fb00300f8c3d30c80310003c00c0c703e
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 10798709207
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe300cc3d0003c0000c4c32
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 10990709207
noncomputable def c2009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30ccc3d0003c0000c4c32
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  decide +kernel
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 11054709207
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef0f4c32f0cbc310003c0000c4c3d
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fcfef0f80fe33f8c33
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 11118709207
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8c32f0c8c3d0003c0000c7c3d
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fcfef0f80fe33f8c33
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 11182709207
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303fcfe03f8cfe30ccc3e30c803e30f4000f000031f0f7c3e
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 11438709207
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30ccc3d0003c0000c4c32
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 11630709207
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003003cc3d0003c0000c4c32
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 11694709207
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003003cc3d0003c0000c4c32
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 11822709207
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003003cc3d0003c0000c4c32
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 11950709207
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003003cc3d0003c0000c4c32
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 12014709207
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003003cc3d0003c0000c4c32
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 12142709207
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003003cc3d0003c0000c4c32
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 12334709207
noncomputable def c2020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff3f80fe33f803330c8c3df0f40310003c0030c7c32
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  decide +kernel
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 12398709207
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003cc3d0003c0000c4c32
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 12462709207
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30cfcfe00cfc3303fbc3d30c80310003c0030f4cfe
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 12654709207
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc8c3e3ff4f3d33f4c3203c7fc000c7f000003c00f300c3d
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30f003cc0f3c3ff33f3cc03303f83fef0cfff3
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 12782709207
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c03303cc3f330f4c320003c0000c40fe
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 14126709207
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30c80fe00c4000f000c3d
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 15406709207
noncomputable def c2026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfef0c80fef3f8c3df0f40310003c00f0c4c32
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  decide +kernel
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 16686709207
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03f8cfef3fbc3d30c80310003c0030f7c32
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 18030709207
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccfef0c80fef3fbc3df0c4c3d00c4000c003c0030c4c32
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 18094709207
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3fb0fe33fbc0330c8c3df0f40310003c00c0c40fe
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 18222709207
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fc00333fbcfec00c0fef0f4c32c0c4000f00003130f70fe
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 18414709207
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d0003c0000c4c32
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 18478709207
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00cc3d0003c0000c4c32
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 18542709207
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d0003c0000c4c32
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 18670709207
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc3d30c80310003c0030f40fe
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 18734709207
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc3330c8c3df0f40310003c00f0c7c32
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 18798709207
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cfc3d30c80310003c0030f7c32
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 18862709207
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc3d30c80310003c0030f40fe
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 19054709207
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe33f7cfd30c8c3d0003c0000c7c3d
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 19118709207
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc3d30c80310003c0030f40fe
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 19182709207
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffcfef0cfc3f03fbc3d30c80310003c0030f4cfe
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 20526709487
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 20526709547
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c43f130f4cfc0003c0003f0ffc
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe0fc80fe33f8c3f
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 21806709247
noncomputable def c2043tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7fcc00c70313333ccc0003c00f030fcc
noncomputable def c2043tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdf0f40fdc3f7cfd
noncomputable def c2043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2043tll c2043tlr
noncomputable def c2043trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f80fec3f8cfecfc8ff233cbcf20fcbff2
noncomputable def c2043trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3fcff8ffefffbc3f
noncomputable def c2043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2043trl c2043trr
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043tll_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tll.values = true := by
  decide +kernel
theorem c2043tlr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tlr.values = true := by
  decide +kernel
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2043tll c2043tlr (by decide +kernel) c2043tll_closed c2043tlr_closed
theorem c2043trl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043trl.values = true := by
  decide +kernel
theorem c2043trr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043trr.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2043trl c2043trr (by decide +kernel) c2043trl_closed c2043trr_closed
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 21806709447
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f403130f4cfc0003c003ff3c3d
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3fe3ff80fe30c83f233f8c3f
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 21806709487
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd3ff00310003c0033f0c3d
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0fc80fe0ffbc3f
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 21806709587
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c3203f4cfd0ff40310fc4cfc0003c003ff0c3d
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ff8c3f03f8cfe0ffbc3f
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 23086709207
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30c80fe00c4000f000c3d
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 24558709207
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fcc3d0003c0000c4c32
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 24622709207
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fcc3d0003c0000c4c32
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 24750709207
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0fe30c8f320f0cc3dff00031fc00000f000300f300f3d
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 24942709207
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f7cc00003c00fc03fc0
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3033cc80fe000c3c3
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 25134709207
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3fe0fcc0ff30c8cfd3ff40310003c0030f40fe
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 25198709207
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff80fe33f8c3d0003c0000c4c32
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 25262709207
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fcc3203f80310003c0030f43f3
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 25454709207
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe30c80fe33f83f10003c0000c4c3d
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 25582709207
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83f330fcc3d0003c0000c4c32
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 1333109287
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf310c0f7c0313f330003103cc703c03cf00f00000003000000f00f0cc
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003fcf0ff03f80cfef33f833f2ccfc830320fcf73f3dcc0c800fe
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 2613109287
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d200001226904800299d6ae829bed00000000228100013788a040558053a3c5b56014e8f00558000100000000004020938000100000029bc400aba0a6fb40
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaba000284f6ae8000a13d74800537a62ada29bd769ab68a6f5da000a00016280028a6f58a015737d9b456d5cdf66d1a4120000e080000053796
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099309) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629bc0010000), (unpackWindows 10 3 5 0x1aba15745d20d5b4ab6adab015748240028000), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099309) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 7733109287
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfef003c303d0c0c833f23c330003100000f00000f000f31
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 15413109287
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5e2a00012271548002b9d00000008a05ebc0a7f6705bd6014f1f00005e222817af02bc79500558057c442af02bc7950055800010000000000402a93800010000002bc4400abc0a7f670
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7af0000ab3cabc0002adf5e38014ffb8ab78a7f5b27ade29fd6c978e0057dc70000015e258002800058a000a2bc56296f5cfec7e1c736000a774055cfec7e1c5520000e0978a80578a6
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099821) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x53f805700a62bc40010000), (unpackWindows 11 3 5 0xbc71ebc15785e2af5bcab7adeb01578aa40028000), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099821) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 16693109287
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d0fcf4003103cc4303d3cf00f0cc00000f00000f00fccc
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cfc0cfef33fbc03fccfc800fe0c0cb30320cfcbc0fe
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 20533109287
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f0cc3f330fcc000000f0003c30003c0
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfc0cfef00fc33f20c0f4333d0c0c800fe
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 21813109287
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfef00fc33f20c0f43032fc0f8003103cc403c000000f0003c330f0f1
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 1333109387
noncomputable def c2064tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6f7600006548000a900055c3c00369000d5c3c01776000025482ef6900000308def69000003180000000000100000a9000001000000000aaf1000001001aaf530
noncomputable def c2064tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6f7b00006aa500000155e22810000500002aa50177b00006aa50000501aaf66c0001b01aaf66c06f6900006954000b60005556000376000d55600000000002281
noncomputable def c2064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25739739015508) c2064tll c2064tlr
noncomputable def c2064trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1b01aaf4aa00000000557960177b000024aa06f7b000064aa0001b01aaadd9000050000048a000bb0004add90037b000cadd90000500aaadd90000500aaf48a
noncomputable def c2064trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x355ec86f0037b000d2b270000500ab8b270001b01ab8b2700000355ec8170037b000d54aa000bb000d57ee0037b000d57ee000bb00052b27
noncomputable def c2064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 803159233706) c2064trl c2064trr
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 895397313) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xd50005501aaf00aaf000060000200000), (unpackWindows 7 4 5 0x6f7b0177b0037b000bb0001b0000500000), c2064t⟩
theorem c2064tll_closed : every (GhostNGram.checkLocal c2064M c2064S 3) c2064tll.values = true := by
  decide +kernel
theorem c2064tlr_closed : every (GhostNGram.checkLocal c2064M c2064S 3) c2064tlr.values = true := by
  decide +kernel
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 3) c2064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25739739015508) c2064tll c2064tlr (by decide +kernel) c2064tll_closed c2064tlr_closed
theorem c2064trl_closed : every (GhostNGram.checkLocal c2064M c2064S 3) c2064trl.values = true := by
  decide +kernel
theorem c2064trr_closed : every (GhostNGram.checkLocal c2064M c2064S 3) c2064trr.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 3) c2064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 803159233706) c2064trl c2064trr (by decide +kernel) c2064trl_closed c2064trr_closed
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 3) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 895397313) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 3893109387
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45a2281000a000a294b2580027442cae0019d10000000228194960000c225258000318000000004000548000100000028b44000548051a34
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x164033a57c05900515d2000a28d249c059004e92f2ca400096e8b2900065ba000a00012280028a2d48a00000145a5805900d1bca
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766920124589) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x51145a00180010000), (unpackWindows 4 3 5 0x2ca402c80028000), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766920124589) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 9013109387
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc00c7f0cf030f0cf3303c0ff03f000003c00f300c0c
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3fc80fe003cf3203c8f3d00f4c3d30c8cf2
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 10293109387
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33fc0f033f0c0303cc00003c00fc003c0
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cff200f80fe30c8f320cc4c3d3cf4cf2
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 14133109387
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff203f8c3f30c8f320cc4c3d3cf4cf2
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 15413109387
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe0ccfc33f20c0f43032fc0f8003103cc403c000000f0003c330f0f1
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 16693109387
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa69ef150b55800284c7d56001a133b55800684cad560000c22b558000318000000004000548000100000029b44000548053b34
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001228b5a80069ad7d6a001a6b7b5a80069ad00000008a040004da2281003a69ef1500f580d3b6c0756034edb000280029a5
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2041035860) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x76a034d7681da80d3dd6016a014d7680fa80d35daed6a001970805a80d3dd60000014da58b5a80025c27d6a00197080fa80d3dd6
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13de3bdc0079a76aaf003a69daabc0004f78ebf016a0142abc0fa80d0aaf003a69ed7880004f78797000a29daa9c1da80d0aaf
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2041034210) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 682022026) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x69ec069805314da00180010000), (unpackWindows 10 3 5 0xe83b5ed6afad4b5a81f5016a003c0028000), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2041035860) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2041034210) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 682022026) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 23093109387
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff203f8c3f30c8f320cc4c3d3cf4cf2
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 15413109487
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf310c0f400313cff3f3fcfc0c4f0fc00ff3f00000000f00000f0033fc
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffc3fbf03f0c3fc00fe0c3fbf032fc0f430320cfc8f0fe
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 16693109487
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03d03cc4303dfcff033fc3cff00031fc3f030fc3c3f3f00000000f00000f0003fc
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0fffc0fff0fe3c0fc30ff0c3fbf03e003f833f20c0cbf0323c0f8f0fe
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 20533109487
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfefc0fc303d0c0c833f23c3f0003100000f00000f000f31
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 21813109487
noncomputable def c2075tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff0f3fc03ff00fc000000f00000f00f0fc
noncomputable def c2075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff4f3fd03ff4f0fd000c40f310c0f433fd
noncomputable def c2075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2075tll c2075tlr
noncomputable def c2075trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff833fe03ff83ff20c0c833f203fc800fe
noncomputable def c2075trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c2075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2075trl c2075trr
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2075t⟩
theorem c2075tll_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tll.values = true := by
  decide +kernel
theorem c2075tlr_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tlr.values = true := by
  decide +kernel
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2075tll c2075tlr (by decide +kernel) c2075tll_closed c2075tlr_closed
theorem c2075trl_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075trl.values = true := by
  decide +kernel
theorem c2075trr_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075trr.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2075trl c2075trr (by decide +kernel) c2075trl_closed c2075trr_closed
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 23093109487
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc830320cfc80f313fff000310c0f40ffc0cff0f3fc03f0000003c00003c03c3f03ffc
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3fffc0fc3ffe3fff8f3fe3c3f833fe03ff8f0ff
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 2613109587
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dfff00310cc7c3c0003c000f03cfc
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0fe333ccf2c3f73fd30c8ff2
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 3893109587
noncomputable def c2078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03cc00f000c00003c00fc00cc0
noncomputable def c2078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7f3c30f3c3c3cf3cfc
noncomputable def c2078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c2078tll c2078tlr
noncomputable def c2078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8cf23fc8f320cf4f3d30c80f2
noncomputable def c2078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333f0fe0cfb33e03fb3fe
noncomputable def c2078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2078trl c2078trr
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078tll_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tll.values = true := by
  decide +kernel
theorem c2078tlr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tlr.values = true := by
  decide +kernel
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c2078tll c2078tlr (by decide +kernel) c2078tll_closed c2078tlr_closed
theorem c2078trl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trl.values = true := by
  decide +kernel
theorem c2078trr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trr.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2078trl c2078trr (by decide +kernel) c2078trl_closed c2078trr_closed
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 9013109587
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00c7f3cf0f0f3cf3f03c0ff03f000003c00f300c3c
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3fc80fe033cf3203c8f3d30f433d30c8cf2
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 10293109587
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3fc0f0f3f3c0303cc00003c00fc003c0
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff20cf80fe30c8f320cc4c3d3cf4cf2
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 14133109587
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03f8cff33c8c3d30c8ff200c7cfcfff03c00003c00f0f0331
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 23093109587
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3fe33fcff230c8cf203f8331fff0031f0f0000f0003c0f3f0c3d
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 10296309287
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4fcc00c43f1f303fc00003c00fc00ccc
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf03f8cfe30c8f320fc8ffe
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 15416309287
noncomputable def c2084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31ff30031c0c7ccc0003c003330fcc
noncomputable def c2084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff4cfd0ff4c3dcfc4ff1ffc7c3d
noncomputable def c2084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2084tll c2084tlr
noncomputable def c2084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3fcbff203f83f2fff4c32f0cb3f2
noncomputable def c2084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c2084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2084trl c2084trr
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2084t⟩
theorem c2084tll_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tll.values = true := by
  decide +kernel
theorem c2084tlr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tlr.values = true := by
  decide +kernel
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2084tll c2084tlr (by decide +kernel) c2084tll_closed c2084tlr_closed
theorem c2084trl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084trl.values = true := by
  decide +kernel
theorem c2084trr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084trr.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2084trl c2084trr (by decide +kernel) c2084trl_closed c2084trr_closed
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 16696309287
noncomputable def c2085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff30031c0c7ccc0003c003330fcc
noncomputable def c2085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7c3d3fc7ff130f40fd
noncomputable def c2085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2085tll c2085tlr
noncomputable def c2085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffc8c3e03fb3f2fff4c320fc8ff2
noncomputable def c2085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c2085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2085trl c2085trr
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085tll_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tll.values = true := by
  decide +kernel
theorem c2085tlr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tlr.values = true := by
  decide +kernel
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2085tll c2085tlr (by decide +kernel) c2085tll_closed c2085tlr_closed
theorem c2085trl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085trl.values = true := by
  decide +kernel
theorem c2085trr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085trr.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2085trl c2085trr (by decide +kernel) c2085trl_closed c2085trr_closed
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 21816309287
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd3fc4c3d33f403133c4ccc0003c003f303f1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcffefffb03f33fbcfe0fcbc3e03f83fe
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 7736309387
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc00c7cc00003c00fc03fc0
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03f8cfe3ff8f323cf43fd30c83f2
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 3896309487
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c80ffd3fff403fd0c0f4f0fd3cff4f3f13c3c403f10fff000003c00033fc000c4fff1
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3c33cf3cf0fffbf3fef3ffbfffef0ff830fefc3f800fef00fbf03ef03f833fe
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 9016309487
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4ffc00c43f1f303fc00003c00fc00cfc
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf03f8cfe30c8f320fc8ffe
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 10296309487
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40fd00c43f130f7fc033f3f000003c00f300ffc
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3ffbc0ffc3cf3e03f83f230c8f3230f8cfe
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 15416309487
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd30f7c3df3f4031f0c4cfc0003c003ff03f1
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3f83f230cbc3203f83fe
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 16696309487
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff40310fc4cfc0003c003ff0c3d
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3fbc3ef0c83f203f83fe
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 20536309487
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccfe0fc80fe3ff83fd0fc4c3d3ff0000f000cfc00c4c32
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 21816309487
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4c3d33f4ffc0003c0033f0031
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3fccfe30c83f203f83fe
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 23096309487
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccfe0fc80fe3ff83fd0fc4c3d3ff0000f000cfc00c4c32
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 7736309587
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4cfc3ff0031fc03cc00003c000c03fc0
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f8cfe3ff8f323cf43fd30c83f2
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 1339509287
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303dcc0f40031300c7c0310c330f0cc0000300003c003f0cc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003c00fe303fbc0feccfc8f3f2cc0c803f20cfcbf3f2
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 2619509287
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2c00c4303dcc0f4f0ccfc33030cc00000f000cc3300031
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00fc03f8c0fef03f8f3f2fcfc833f230fcbc3f2ccfc800fe
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 10299509287
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f203f80310003c003330c3d
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 15419509287
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c323ff4c32f0f4c3130f4cfd00c4fccff30ccc0003c00f333031
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3fffffb3fe3ffb03ff3fb0fe33fbff2cfc8ff203f83fe
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 16699509287
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbc3dc0c4c3d30c8fccff30ccc0003c00f330031
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfffffecff8ffec0fccfef3f80feffc8c3ec3f83fe
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 21819509287
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ff130f4c323f300310003c003330cf1
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3fc3fe03f8cfef3f8ffe
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 7739509387
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0c3cf323cf4c320fc8ccc00c7f000003c00f300c3d
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 2619509487
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0310c0f7f0fc00000f0000c3f00031
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03fc0fe3c03ff3f2cc0c803f23cfc800fe
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 9019509487
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c83f203f80310003c0033f0c3d
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 10299509487
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230f80fe00c4c3d0003c0033f0c32
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 15419509487
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30c8c3df0f7cfd3ff00310003c0033f3c31
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fc80fe33f8ffe
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 16699509487
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d30cbc323ff00310003c0033f0c3d
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fe03f8cfef3f8ffe
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 20539509487
noncomputable def c2109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c83f203f80310003c0033f0c3d
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2109t⟩
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  decide +kernel
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 21819509487
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff03f8c320fc83fe33f403130f4cfc0003c003ff0ffd
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 23099509487
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0ff80fe33f8ffe30c803130f4cfc0003c003ff03f2
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 7739509587
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f203f8c3230f4f3d3cc8ffcff00cfcfc00000f000300f300031
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 126709227
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f4c3203f80cc0003c000030031
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 126709247
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4031c0c40cc0003c0030330cc
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe30c80f2c3cb0fe
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 126709267
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03df00f40031fc03000cc000f4000c0c03330000000030003c000f00c
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c03c3fc3c8003e003f800f20c3cbc032000c8c0320c0c8f0f2
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 126709327
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0cc3230f4f3d3ccbcc003303000003c00fc00031
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 126709347
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3d30c8cf203300310003c00f030331
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 126709367
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc00c430c0030c0c3c33f003303c000000c003c03cc0
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303c803e03f8c320cc8f3d30f433d00c8f32
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 126709427
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f4c3203f80fc0003c0030f0031
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 126709447
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80310003c0003f0c3d
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 126709527
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c000f000fc
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff203f8c3200c433130f4cf2
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 126709567
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c3f230f4c3203f83fc3ff00fc0003c0033f0031
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 126709587
noncomputable def c2123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80310003c0003f0c3d
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2123t⟩
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  decide +kernel
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 190709227
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fdcc0f400fdf00c40031300c4303d3c333c00c0c330f00000003000030033f0cc
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c3ccf0cf3c300f0cc0fef03f833c3fcfcb33f23cfc803f20c0cb30320cfc800fe
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 190709247
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f7c0fd0c0f4c03df00f7303d000c430ccfc330f00c00000f000fc033c031
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c3fcf0fc0fefcfc800fe00f0ff0f200fcb30f2cc0c830f23c3c8f3f2
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 190709267
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f40031300f7c03d3c033f00c0000330003c00030cc
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc03e003f830c33c3cbf0f2f00c830320c3c803f2
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 190709327
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30fc80fe30c8f3d03f4f3200c430c3333f000003c00f300c3d
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 190709347
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c30ccc00c7cc00003c00fc00c0c
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c83f203f8c320cf4f3d03f4f32
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
