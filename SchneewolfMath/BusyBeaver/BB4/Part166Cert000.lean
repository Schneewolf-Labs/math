import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def c0M : Machine 4 := unpackMachine4 1027988877
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce00cc00e33f400203380f10fc400c00c00f00330c3d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 709588877
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c3300c800e03380f130f400c00c3c300330cfd
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 454388877
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c000cc030f31
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3333bcce030c0ce30f7c3d00cb0ce
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 707828897
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303f43c203380f100c0c300030c3d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 709428897
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f700c00c0c3000300f1
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef3380cecfc8ff2ffcb0ce
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 836468897
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331c0cc4c331f0cc7c00c000c0000c300300331
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c730f13c3c700f13ccc7f331003c430f1
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030800c2c030bf03dc00f4303d3c0f43002
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cff0ce000cf30ce0033b00ce0c338f0ce
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 3587348897
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3803333f43f130f40cef0c403130c400c00c00f003300f1
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 9987348897
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3803333f43f130f40cef0c403130c400c00c00f003300f1
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 16387348897
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f0338c3d33f43ce03c4c31f0c400c00c00f003303f1
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1156308897
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f300cc3c203383333cf40f130f400c00c03300c300c2
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1156468897
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c000cc030f31
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c338ccef33b0c230f7c3d03080ce
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 709588977
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8cfdf3f4c3d33c7cf1f0f70ccf0300cc0030030c0c3c30c0300f1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cffce0f38fce30ccccef0380cefccbc320cc8f32303bcce
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 3843989037
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200380ce03c4c3d00c0c3000f00fd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 16643989037
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70f133c4c3d00f303c00c303030c00f1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0ce33380ff3f08c0ec3f43c2cf080ce
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 68789037
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc03f3303c000f0303c3c0f003f0c0fc0f030000c03030fc0c0c3f0
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff10c0f4cff103fc70ff10ffc4c3fc003c403fc0c3f330fcc0ff300f1
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ce00f38c3c200f0b03c20033833fdccff730fdc03f430fd3c3f4f3fd
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03cfc0f0f03cff380f0333c0f0fce33f3b33ce30f3833ce03f383fce
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 132789037
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf030033803ce0c3f4303d003f403c2003c4303c003f0f030000c03030000f003f1
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 388789037
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030f080ce03f4c3d3cf43fd0cf0ff000f0f3000c0c3033c00f1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 452789037
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800058d0000000ca040003706281dc1c000e6d1ce700039b4839c000e6d0bb800039d4dc260001231ce9800048c83a60001232134800018000000000601d3480001800426000060000800009ac
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x17601d61780000db8303dc1c01b5d39ce7006d74e839c01b5d38bb8006d74e0000002e05800800036cd017601b6f8770980036a573a6000da960e980036a52eee000ead4000006dc42
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685477273) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b7001b40018000), (unpackWindows 11 3 5 0x2ef709c1d373a65dc00086e0e839ce7380028000), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685477273) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 772789037
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fc003c400fcc03f0c0fc000f0303c000c030303c0c3303c
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f700fd0c3f730fdfcfc4303d0cfc733f13cfc400fd
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3ce0cf3803cec0f38c3cef0f0800ce00f0b03c230f0b00ce
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff33c3ccccf333cf3bf3ce03ccfcf33
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1028789037
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2000026b12e9800048c73a600012301098db6c9c0426000060000036c718000000000601334800018074d20000602699800048c
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281041c36d66d20e9806d4d484f201b6b61ce700039b474d2000e6d269700039b44b9c000e6d20e700039b4
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2204924332) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb81683a6000da9400800036cd042636d5b952e980036a5000a0001634002b6c758d9a66000da95ce980036a5
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdb6383839c01b5d38107006d74e0020dab5d392e7006d74e000001b6d09d34806d74e9a5c01b5d39ce7006d74e
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93239318) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93205121) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6db0db500dadb1c0018000), (unpackWindows 13 3 5 0x21383a6e74d2e9cd330020083a0e739ce4b9d34b9d348000), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2204924332) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93239318) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93205121) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1092789037
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f080ce03f4c3d3cf43fd0cf0ff000f0f3000c0c3033c00f1
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 3845589037
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40f100c0c3000f30f1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0ce333f00ecfc8ff2ffc80ce
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 16645589037
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd33c7cf130f703c03c4c3000c303000f30f1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff0ce333bcceffcbc0e0fcb3f23fc80ce
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 70389037
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0c0f3303c3c0f3f030000c030303c0c0003c
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d30ff000f1c03c403fc303f030fccc3f303fc
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cec0fc8c3f200338f0fdc03f430fdcc3f403f2
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33cec0f38c3ce0cf380fc3
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 198389037
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf380fc300fc800fd0c3f400ce003c4303c003f0f030000c03030000f0303d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 390389037
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3f203380fd30f4f3d0ff433c3fc003c3cc003030c033033c00f1
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 454389037
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36e6281016001b6750000000328184dc000e6d1ce700039b49b9c000e6d0b0980039b484e60001231ce9800048c9ba60001232734800018000000000601d3480001800426000060000800009ac
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa36d61980000db730384dc01b5d39ce7006d74e9b9c01b5d38b09806d74e0000002e05800800036cd017201b6b766e980036a5000a36df265ce980036a584e6000da94000006dbc2
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090061) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b6e01b40018000), (unpackWindows 11 3 5 0x109ccb09cdd373a602c0008426e9b9ce7380028000), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090061) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 710389037
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f3c0fcfc0f000fcc03f0003c0c0f0f030000c03030fc0c3303c
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fd0c3f700f10c0f400fd3cff3f3fcfc3f033fcccff000f1
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3cec033803cec0f38c3f2f0fc803f23c3f7f0fdc0fc800ce
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3ccf38f3cefcf38cff3
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 774389037
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fc303f3303c3c0f000fcfc0c0003c000c030303c0c0303c
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f4303d003f700fd30ff000f1cc3f003fcc0ff300f1
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ce30f3800cec033803ce00fcb03f20cff733fd3cff4c3f2
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc0ff3c3fcccff333f383fceccf380fcec3f3b3fce
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 838389037
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fccc0f000fcc03f0003c000c030303c0c0303c
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f20c3f730fd00fc800fd003c700f10c0f700fd
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ce30f3bc3ce0cf3803cef0fc800cec033b03ce
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcf380ff3c3fcfcff3
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 1030389037
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x84f201b6b7335700039b49e6a000e6d1ce700039b4002000026b000836e79acab9c000e6d3359800048c73a60001232ae9800048c04260000600000000018074d20000602b3480001800000db9c6001098db7c9c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xdb7383cd5c01b5d3a79a806d74e739c01b5d380005ceb816000001b6f0aae7006d74e0020000db36ae980036a5cd66000da94002b6e758d0001738ca04002800058d73a6000da94000000b816
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdb700dadb9c0018000), (unpackWindows 11 3 5 0x109e679ae6b30427574dce98010cd5d5739ce70000), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 1094389037
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281042601b6b700080db79e49d5c000e6d1ce700039b4ab9c000e6d213a80039b49d660001231ce9800048caba60001232b34800018000000000601d3480001800426000060000800009ac
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84ea01b5d380000db7383ab9c01b5d38000006dbc2739c01b5d3a757006d74e0000002e05a75980036a50020000db35ce980036a5000a00016340028db7c9daba6000da9400036f9816
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57569921) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b6e01b40018000), (unpackWindows 10 3 5 0x213aceb30427574dce980109d5d5739ce70000), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57569921) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 453589077
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce03c403000f0c3d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 709589077
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f4cf103c70f1f3c703c03f3c3000c303000f30fc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc330f3b3ce3f3b0ce3338c0ef3f4c32033bcce
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 1093589077
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c70f133c703c00c303000f00fc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333383cecf380ce33f4c32303b0ce
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 7686389077
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80ce3cf40f130f403c00c03300cf0c32
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 8966389077
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c003cc0f0f31
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf333bcce033c0ce30f7c3d30cb0ce
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 21766389077
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff130f43f1c3c4cf1cfc40fcc3f003c00c3030c0f00f1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f3b3ce3f380cec338c3233f7cfd3038cce
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 196309097
noncomputable def c38tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003c03cf03f30cfcc0003c03cc30f30000c03030cc0c0cf30
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3dcfcf43cf1cf3c4303d033c70cf133cf000f1c03c4ccf1
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200508) c38tll c38tlr
noncomputable def c38trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c20cf08c00200f0b03c2033f70cfd003f700fd303f4ccfd
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c3ccecf33830030333b0cce0033b00ce30338ccce
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c38t⟩
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tll.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200508) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trl.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 452309097
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ccc30338f3d0308c0330f40f100f403c00c03300cf033d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 452469097
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f403dc0f4cf103c70f1f3c4f310cc73310cf003000f303cccf3f31
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3300cf0333380cec33bcce33080c2c308f3d0cf733dfcf7cc2
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1987349097
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf103f00f1c3c403c00c3030f0c303c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3b3ce30cf0cef0f4cfd0338cce
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 3267349097
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f103f30fc00c3c3000f3031
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cfceff38c33c3383ce33f7cfd033b3ce
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 8387349097
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303ccfd03383ce03f00f100c3c3000f0c3d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 10947349097
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f00380ce0f380f130f403c00c3c3003f0cfd
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 14787349097
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd03383ce03f00f100c3c3000f0c3d
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 16067349097
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f1c3c40fc00c3c3000f30fc
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3f3bfce30cc3cef3f40cec33b3ce
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 18627349097
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f130f40fc00c3c3000f30fc
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff38c33f0cf3ce033b0ce0f38fce
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 21187349097
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd03383ce03f00f100c3c3000f0c3d
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 23747349097
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd03383ce03f00f100c3c3000f0c3d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 25027349097
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0338ffc03c4c3d03f0cfc00c3c3000f03fc
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cc3f330fccff
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 836469097
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f0080ce03c403000f0c3d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 15107349097
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd03383ce03f00f100c3c3000f0c3d
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1091829097
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3c20338c3d00c003c03c40fd
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1092309097
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf303383fd0f08c333cf40f130f403c00c03300cf00fd
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1092789097
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf330cc3c2033833303f4c3d3cf433c00c003c03c43fd
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1093429097
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40f100c003cc0f30f1
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef3380cecfc8ff2ffcb0ce
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 10179349097
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c003cc0f0f31
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff338c33033f0ce30f7c3d0338cce
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 132789177
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303080ce03c403000f0c3d
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 132789197
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303080ce0c0c03d00c003c03c4c3d
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 452309197
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ccf033103c703c00c033000f033c
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30338cce030ff3df0f433d3cf40c2
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 452789197
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4f31f0c4331fcc733c00c703c00c003c0cf0c31
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c303333bcce030ff3d030833d30f7c3d3cf40ce
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 453909197
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f43f13fc40f1cff033133c70fcccf00fcc0f00300fc003c0cf03fc
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0cfce33383ce030c0f23ff7ffd33f433d3cf7f3df3f40ce
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 454389197
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f4cf10cc40f13fc733cc3f303c00c003c0cf33fc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc33f380c3330c0f2033bcfd3cf7f3dfff4cce
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 18627349197
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383ce33f40f130f7cfd33f00fcc3f003c00c3c3030f3cfc
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcff3ffcc0f3ff3bc330fcfc3f
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 14979349197
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff03cc0ce0f383f330f40fc03c403c00c3c30f0f0cfd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 4551188817
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f100f4c3100c0c3000c7c31
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003c00e00080c20f080ce
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 5831188817
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f080ce00ccc3d03f40f100c0c3000f40c2
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 17351188817
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4c0200f4c3d03f7c3103c703100c0c3030c70f1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc33b03300fffc2303b3c2c3083c23f080ce
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 18631188817
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0b3c20308cfdf3f70c203f403d30f40f100c3c30c3c70fd
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f30cfc3330ff3ce3f3b0ceff080ce0f3bfce
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 135988817
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303080ce00f403003c4c3d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1543988817
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3d00c00f100f40c2
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 8455988817
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f403d00c00f133c703d
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce0ccccc23cf7f3d03080ce
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 21255988817
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7f3d03f733df0f433d3cf703d3fc403d33c403003c00f10fc4c3d
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383333338fc203383ce330bffd030b3fdf3f43fd3ff43c2
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 4552788817
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f3f7032c3f4c3d03f4cfdc3c7c3103c403100c3c3030c403d
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccfff3b3ce3f38c33c33b00e0338ff20fcb3f2ffc83ce
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 5832788817
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc80fdc3f40f2c3c403d00c0c3003c4c3d
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00f303cccfc3380333fcbff2033b033
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 17352788817
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f3f7c32c3f4c3d03f4cfdc3c7c3103c703100c3c3030c403d
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccffff3b3ce3f3bc33c33bc0e0338ff20fcb3f2ffc83ce
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 18632788817
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fcb0fd33f7cfd00f4c3d00c3c3003c40fd
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3f3bfceffc80ce0f3bc33
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 73588857
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f2033803d00c00cc03c4c3d
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 73588877
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c330f40f2003bc3103c403100c00cc30c403d
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 73589057
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f2033803d00c00fc03c4c3d
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 73589077
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0c40f1c3c703100c00fcc3f0c31
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0ce03cb0f2303b0ce
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 201588817
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80ce00f403003c4c3d
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 8137588817
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf7c3dc0f4c3d0cf4cf13fc433100c033003c403d
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf0338cce3f380f233cb3fdc3f7cfdfff4ff2
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 20937588817
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf0f703d30f40fd3fc4cf10fc433100c03f003c403d
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff0f380ce3338fce0fc80f233c8ffd0ff73fdfff4ff2
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 713588837
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0cec3c80ce0fccc3dc3c403df330030c030ccc03c40f2
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 713588877
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0c40f1c3c403100c0cccf330c31
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0ce03cb0f2c03b0ce
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 713588977
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c830e033803d00c0ccc03c4c3d
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 713589077
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0c40f1c3c703100c0cfcf3f0c31
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0ce03cb0f2f03b0ce
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 8521588817
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f433dccf403d00c033003c703d
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3338fce0fccff2cff40f233c80ce
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 21321588817
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4c3d03f70fd0fc403d00c03f003c703d
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffccce0f38fce0fc8ff23ff40f233c80ce
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 3274388817
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f100f4c3100c0c3000c7c31
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003c00e00080c20f080ce
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 4554388817
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c3c200380ce30f40fd00c0c3003c4002
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 5834388817
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00380ce00cc0fd00080f100c0c3030f43c2
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 8394388817
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x20c0f4333d003f400f1000c0303000cc00cf1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c00330003c00ce00f08000e00c380cce
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 9674388817
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f4cf1f3c7c3d03c4f31fcc433100c0c30ccc70f1
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fccec338cce00cc00ec038fc20f0b3c2ff080ce
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 16074388817
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303fc3c200380ce30f40fd00c0c3003c4002
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 17354388817
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd000b0f100c0c3003c4c3d
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc33803303fcc0ecf08fc200380ce
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 18634388817
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0bcfdc3f4cfd000b0f130f7c3000c0c3003c40fd
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc33ff3803330fc3cecf380ceff0800ec338fce
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 21194388817
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40f100c0c300fc03f1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03303fc0ce00083c200383ce
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 22474388817
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0ff03383c200383ce33f4c3d03f40f100c0c300fc4002
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1034388817
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00200380ce0fc4c3d00c00f003c4cfd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1291508897
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7ccc00c0c3033300f1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0cec33bff20fcb3f23fc800e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 2571508897
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f1f33003100c0c303330c31
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c00e033b0cecfc8ff2c3f40320fcbff2
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 3851508897
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7ccc00c0c3033300f1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0cec33bff20fcb3f23fc800e
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 7691508897
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec03c0320fc800e03c4c3d00c0c3033300fd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 8971508897
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec03c3f203f4032003bc3103c4ccc00c0c3030c4c3d
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 10251508897
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03383ce0fc803230c800e03f40f130f7c3000c0c303330cfd
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 14091508897
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7ccc00c0c3033300f1
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0cec33bff20fcb3f23fc800e
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 15371508897
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c4c3df330c3100c0c303333c31
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00380cec338ff200c83f2cfcbff2
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 16651508897
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd00cb0fd30f40fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b03f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 20491508897
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4fcc03c4ff000c0c3033c0ccc
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc00e0ff40320fc80ce
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 21771508897
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf3c4c3df0f40f1c3c4ccc00c0c30f330cf1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0fc0cec338cceffc800e0fcb3f23fcb00e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1291509097
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd33c7cf130f7cfc03c4c3000c303033f30f1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bc0f033b0ce333bff2003b3f200c83f23fcb00e
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 2571509097
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f1f3f303100c0c3033f0c31
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00e033b0cecfc8ff2c3f40320fcbff2
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 3851509097
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7cfc00c0c3033f00f1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00380cec338ff2c0c83f2cfcbff2
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 8971509097
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0320fc800e03c4c3d00c0c3033f00fd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 10251509097
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c3d03f70fdf3f00f100c0c3033f30f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e033b0ceffc800e0fcb3f23fc8c0e
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 14091509097
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f40fdc3f7cfc03c7c3000c0c3033f30f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 15371509097
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33bc3f00c83f200380f130f4cfc00c0c30f0c40fd
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 16651509097
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd00cb0fd30f40fd33f7cfc03c7c3000c0c3033f30f1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 20491509097
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef0fc0320fc800e03c4c3d00c0c3033f00fd
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 21771509097
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cef0fc00e00c83f20338c3d03f4cfc00c0c3003c4cfd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 23051509097
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c3d03f70fdf3f00f100c0c3033f30f1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 395989137
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c0300c800e03383f130f403c00c00f003c4cfd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 14539988817
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc0ce03c800e0f38c3d33f40f100c3c3000f4032
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 21067988817
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce0f38c3d33f40f100c00f00fc4032
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 715988817
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce30f4cfd00c3c3003c4032
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1035988957
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c00ccc330f31
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0ce333bcce003b00e30f7c3d00c80ce
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 1035989037
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c3300c800e03380f130f4c3c00c3c3003f0cfd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1035989137
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce30cc00e3ff403203383f130f40fc00c03f003c4cfd
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1035989157
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30cc03200380ce0fc4c3d00c00fc03c4cfd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1035989197
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc3f3033803200383ce33f43f130f40fc00c03f003c4ffd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 21707988817
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303fc0ce00c800e0f38c3d33f40f100c03f00fc4ffd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 76789037
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff030fccc3f0003c000c03030fc0c0f03c
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcb00fd3c3f4303d30ff000f1c03c400fd
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c134tll c134tlr
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0c0fc30030f00c3c3f0c33cec0338c0cec003b03f230fc8000e0033b33ce
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 460788817
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f133c7cf13cc7f3100c0331ccc40f1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3333bcce030c0ce00c800ec03b0ce
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 716789037
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce03cc03200380ce03c4c3d00c3c3030f0cfd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 716789097
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3230f4cfdf3f40f100c3c3030f30f1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ff3bc3303cf3ce033b0ce0f38fce
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 14988788817
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc00e03383ce30f4cfd00c3c3003c4032
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 4557588817
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00380ce00cc0fd00080f100c0c3030f43c2
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3854708837
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f4ccc00c0c30c033ccc
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec338ff200c83f2cfcbff2
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 3854708857
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3df0c40f1c3c7cccc0c7c0c00c0c303330c31
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce003cff2ffc80cef3c83f2c3f403233cb3f2
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 3854708897
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7ccc00c0c3033300f1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0ce003fff20fcb3f23fc80ce
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 3854708937
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30c0c0c30f0c33c0ff000c0c303cc000c
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c0f20fc80ce0ff403230f4f3d03f4332
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 3854709057
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fdf3f00f100c0c3033f30f1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33800fffc80ce0fcb3f23fcb0ce
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 3854709097
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7cfc00c0c3033f00f1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033b0ce003cff2c0c83f2cfcbff2
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 3854709197
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3c0320fc80ce03c4c3d00c0c3033f00fd
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 4559188817
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff200c8cfdf3f43f203f70f130f7c3000c0c3003c70fd
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc33003f0cfff3b3ce3f3b0cec0380ce0f38033
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 3919508817
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3ce00380ce000cc3d33f40f100c00f00fc4032
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 3983508817
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c003003c0ce00c800e0f38c3d03c43f130c403003c0031f0c4cfd
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 4303508817
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c003003c0ce00c800e0f38c3d03c43f130c403003c0031f0c4cfd
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 4559508817
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc4c3d03f43f000c0c3003c00f1
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce00c83f200383ce
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 4623508817
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf00cc00f033803200383ce30f40f10fc4c3100c00f0f0c4cfd
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 4751508817
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00f00cc0ce0f38c3300c8c3d33f40f100c00f00fc400e
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 5837428817
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f080ce00ccc3d00c0c3003c40fd
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 5837588817
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce00cc00f30f40fd00c0c3003c43c2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 5838068817
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff31f3cc43f31cfcc70f31000c0303003cc4cf31
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f7f3f10c0f733f1003c700f10cfc4f3f1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033bc3c20033b03c23c3f7f0fd00f08c3c2
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f000f3033c0033ccf38f3cefcf38000f
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 5838868817
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03383ce00cc0fd33f40f100c0c3030f43f2
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 5839028817
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203f70fd0fcb0f100c0c3003c4c3d
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003ccceffc80cec33bcce
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 5839188817
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203f70fd0fcb0f100c0c3003c4c3d
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c033ffc80cec33800f
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part166
