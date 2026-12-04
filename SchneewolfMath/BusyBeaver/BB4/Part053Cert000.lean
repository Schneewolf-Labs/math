import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c0M : Machine 4 := unpackMachine4 384693207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300b00300c4000300000d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 384709207
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc02000c00d0000c0000c4002
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 384717207
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3003300800300c4000300000d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 384757367
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc02000f00300c403d0000c000030002
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 384757387
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033008003c00c0310000c00003003d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 2944757527
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a18032a2f2b541951d300000032a2f00541951d30000000004000001951100000a001a480b541951d30
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6aa8eaa8405aaa3aaa12d6aa8eaa8400000d2795432e001a58000000022810000a888a04002aa3aaa1
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922189203644) c5tll c5tlr
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x431e001952eb5400ca647001e001952c05400ca64701500000c0d97c00003032d50032991cb5a995146a432e000306805a995146a000a000102aa860006ba92a180349f76a8600d27dd000a654502ab5a995146a
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165146025) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x32a203280030000), (unpackWindows 11 3 5 0x865eb5a96b5016b5430a8656a82d5002a00028000), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922189203644) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165146025) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 4224757527
noncomputable def c6tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x32a2f328c80169206532005a48194cd9519202a33654648328cd9519202a32005a48194cc5519202a33154648328cc551920000a001a4800000000100000065444000004551100000b1546480002d951920
noncomputable def c6tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3286595195065191546540a8659519502a1915465410ca02ca8bca3280b2a2f3286455195046500b2a2f28ca2a2a8bc01500b2a2f29942a2a8bc0150a8aa2f11942a2a8bc4328a8aa2f299402ca8bc
noncomputable def c6tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44214460) c6tlll c6tllr
noncomputable def c6tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x299402d2cb101500b4b2c519402d2cb14328a8cb2c51942a32cb1a650a8cb2c68ca2a32cb10000a8c9e540002a2228100000349e5594600169502a18005a543286001695000000008a040542a32cb1
noncomputable def c6tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d95140a000a6545028002c55140aa3280b49f9699402d27e543280b49f94002800040a01500b49f950ca2a327e5a328a8c9f951942a327e5a3280b4b2c40542a327e5a650a8c9f9519402d27e5
noncomputable def c6tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153738550449) c6tlrl c6tlrr
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736871057744) c6tll c6tlr
noncomputable def c6trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca3265451299460016a2a2a326545128a860016a2aca1965468a99465951a2aca18005a8a99464551a2a2a1915468ab2864551a2aca1865468ab2860006a2a6518001a8a8a861951a2a651865468a8a865951a2a
noncomputable def c6trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x299400ca6470150032991d19400ca64743280002c6d94c801644a01500000c0e8ca0000b1b2a32005912b28cd95144a6533654512994cc55144a2a33154512b28cc55144a2a33654512b28c801644a
noncomputable def c6trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1738548778058) c6trll c6trlr
noncomputable def c6trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3287995154b001e654552ca87995154ba3280b2991e99402ca64743280b2991c007800654b01500b2991d0ca2a2a647a328a8a991d1942a2a647a328032991c0542a2a647a650a8a991d19402ca647
noncomputable def c6trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28ca0000b5ba6500002d6d0ca0000b5b651e005952ca87801654bca1e005952d1940000b5bca1f654552c007d95154b2a1f654552f287c55154b001f154552ca87c55154b651f154552d947d95154b
noncomputable def c6trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737206601035) c6trrl c6trrr
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153736418887) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165145642) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x16b2a31544ca882ca545403280030000), (unpackWindows 13 3 5 0x3299ca3254668ca219465199430a865328465002a00028000), c6t⟩
theorem c6tlll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlll.values = true := by
  decide +kernel
theorem c6tllr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tllr.values = true := by
  decide +kernel
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44214460) c6tlll c6tllr (by decide +kernel) c6tlll_closed c6tllr_closed
theorem c6tlrl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlrl.values = true := by
  decide +kernel
theorem c6tlrr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlrr.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153738550449) c6tlrl c6tlrr (by decide +kernel) c6tlrl_closed c6tlrr_closed
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736871057744) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trll.values = true := by
  decide +kernel
theorem c6trlr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trlr.values = true := by
  decide +kernel
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1738548778058) c6trll c6trlr (by decide +kernel) c6trll_closed c6trlr_closed
theorem c6trrl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trrl.values = true := by
  decide +kernel
theorem c6trrr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trrr.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737206601035) c6trrl c6trrr (by decide +kernel) c6trrl_closed c6trrr_closed
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153736418887) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165145642) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 17024757527
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30330c00330000c0000003000cc00030c0
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f40331000f4c33c000f0c03c00cf00031
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c7tll c7tlr
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cff3cc3300ff30c3cc00c30c30f30cc0030f30b3cc20c308c33d0c00b3002cc3083003
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 391157547
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1300c7c031003c4c03cf00f33000000003000000f00031
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f30033c03bf00e3000c3002cc008c03dfc3c4003df00f4300e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 397557547
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc02303b00300c40f10000c0000f003d
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 403957547
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc02303b00300c40f10000c0000f003d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 407157547
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc02303b00300c40f10000c0000f003d
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 410357547
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300cc0e300800e000c0f100f403c0000c0000c4002
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 435957547
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc033ffb00330f803d3008cfe03c43fc00c403c0000c0003f03f1
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1664757567
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2c00cc0300c403d0000c0000f0c02
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2944757567
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2c00cc0300c403d0000c0000f0c02
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 4224757567
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f0308003c00c03d000803c0000c0000c4c02
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 5504757567
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c0c2000f00300c403d0000c0000f0c02
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 8064757567
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2c00cc0300c403d0000c0000f0c02
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 9344757567
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2c00cc0300c403d0000c0000f0c02
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 10624757567
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f0308003c00c03d000803c0000c0000c4c02
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 11904757567
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c0c2000f00300c403d0000c0000f0c02
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 14464757567
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 17024757567
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 18304757567
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 20864757567
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4c0200c433100f4cc000f0f000000c00030033c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f330c03fc0ff3033c0f0030308cc2300f0c3
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 23424757567
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 24704757567
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0200c403d3008f000000c000c0003c
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300fcf03c00cc03cc0c0c3
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 384757587
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c33c0c0c3300cf02c00f30300f403c00c43000000c003c00c02
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1664773207
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc4c0310f3000cc0c33033cc00c30000c0c03003000000030000cc00330c0
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003cc30fcf30b30c20f308c003cc008c33d0c008c03d30cc4003d00cf430c2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 2944773207
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb06da6a4059c1b69a92a9c0341a9400041a228100000341a566a700d06a55392001a140b351a0db389cd46836ce00028006828000000004000001a0d10001546836ce00000002281
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cd40341cde73500d073772680000c0e7399a0d55a01540000c0c05500d0737016668355680029a0d50a5392000286a6a700064c19ce706da6a4aa700064c1000a0001428b399a0d55a
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771418188201) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a068340030000), (unpackWindows 11 3 5 0x139ccb3980b39a9c553a735166a0154a7240028000), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771418188201) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 4224773207
noncomputable def c31tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6226b72dc818862dcb7209a18b72dc80a89adcb720000a0019c80002adcb7200000000040000019cb1000000b72c400a862dcb720
noncomputable def c31tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a180041c82689c1cb7202a180041c8188600107209a19072dc80a89c1cb720000b072dc80a8641cb7206219072dc81889c1cb720
noncomputable def c31tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648298010400) c31tlll c31tllr
noncomputable def c31tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150083a6c4054396e9b14310e5ba6c5134396e9b10000e588a0400000ce59562260041c82689801072000000008a04000396e595
noncomputable def c31tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x299cb40a43100839735134020e5cd000a0001029134396e5cd44d0083a6c4054396e5cd4310e5b9734054020e5cd
noncomputable def c31tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152127134129) c31tlrl c31tlrr
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724104709920) c31tll c31tlr
noncomputable def c31trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a26672d0ea68619cb43a2a26672d0e988999cb43a9a1800190e8a8619cb43a000b072d028a86000643a621800190e988619cb43a
noncomputable def c31trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa89c1cb43a2a19072d0e988641cb43a9a19072d0e9889adcb43a6218b72d0ea6862dcb43a2a26b72d0ea689adcb43a
noncomputable def c31trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723213136954) c31trll c31trlr
noncomputable def c31trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15003398be689801043a01500000c0d0c4000081b9a1800410e8a89801043a9a27072d0e8a86001043a621800410e9889801043a
noncomputable def c31trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11340000843431008398bd134020e62f4310000210d134396e62f44d003398bc054396e62f4310e5b98bc054020e62f
noncomputable def c31trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152125822511) c31trrl c31trrr
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1686246306874) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719107082) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x10041ce5b806741cb5b96672c0030000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c31t⟩
theorem c31tlll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlll.values = true := by
  decide +kernel
theorem c31tllr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tllr.values = true := by
  decide +kernel
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648298010400) c31tlll c31tllr (by decide +kernel) c31tlll_closed c31tllr_closed
theorem c31tlrl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlrl.values = true := by
  decide +kernel
theorem c31tlrr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlrr.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152127134129) c31tlrl c31tlrr (by decide +kernel) c31tlrl_closed c31tlrr_closed
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724104709920) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trll.values = true := by
  decide +kernel
theorem c31trlr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trlr.values = true := by
  decide +kernel
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723213136954) c31trll c31trlr (by decide +kernel) c31trll_closed c31trlr_closed
theorem c31trrl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trrl.values = true := by
  decide +kernel
theorem c31trrr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trrr.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152125822511) c31trrl c31trrr (by decide +kernel) c31trrl_closed c31trrr_closed
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1686246306874) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719107082) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 5504773367
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33000f000fc0000c00f00000000c0000c000cc00
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002000f4303d030f40c310033000310c0c40331
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 192) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c03c000cc003f000c33020f008fc0200c0830c2
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303cc0c33003fc303f300f030330c0c00c3
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 192) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 5504773567
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d0c0f400310c0c403313c00000c000000c0000c00000fc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0030003cc00f0000f00033c00830c200f08c003
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 8064773207
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc02330b00300c43310000c00030003d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 9344773367
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f4003d0c0f40c31000c4303100cc400c000c0033000f00000000c000f0003f00000cc
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3303cc0c33003fc303f300cc3030030fc0030c308c00300c08f0020f008fc020cc08cc03
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 9344773567
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d000c4303100cc400c00000030003c00000fc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0033003c03c20c008f0020c308c003
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 10624773207
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc02330b00300c43310000c00030003d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 11904773247
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300f00f3008cc2c00c0310cc40c00000c00003003d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 11904773267
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000cc02330b00300f40310cc40c00000c000030002
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 11904773367
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000cc02330b00300f40310cc40c00000c000030002
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 11904773447
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c3103f0cfcf3f003c30f3c000000c000303c3c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03c03ccc2c00cc03f0f4c020cc403d30f7c02
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 11904773467
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300f00f3008cc2c00c0310cc40c00000c0000f003d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 11904773567
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000c0c2330b00300f40310cc40c00000c0000f0c02
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 14464773207
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc40cc00f3033cc00030030c0000003000cc00330c0
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc3cc23000cc03f30cf43002000f4c03d00cf430c2
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 15744773227
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x14c7984ce8015b31e6133a00c8140001886015b3066138171b6cc1984e05c3172c000661c053200066144c6cc8001985130000500019830000000000080000001984c20032044001e60c0014c1984e05c
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6cc8007984d1453200062115115b6d84ce6cc5b6db61339b3114c8007984d15b3170066132d0001584ce6cc4000000661315000000002140400006130850114c5c01984cb4015b61339b31
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482464305041024) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x15b6c661330e9b6db1984cc3a3172c00007068c81100018c220056c661330e8000500000c0a0001466133028531700078b6114c5c00062d85b31700018b616cc5c001e2d8400057984cc0a
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x15b3007985d3db6cc01e6174f15b3001985d3db6cc0066174f0053007985d3d72dc00000603811300000786cc5cb00001c7a15b6de61330e9b6db7984cc3a005300000180c014c0066174f
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1492392397882) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478425003462993) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1e01e6001987984c6613000180000), (unpackWindows 14 3 6 0x6cc8053206db6c56db0056db31714c5cc8116db3056cc00530c5cb000140000), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482464305041024) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1492392397882) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478425003462993) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 15744773247
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1546a459a2f751a8fd4c54d2001a9800551a8fd4c000000004000001a8f100000a001a8a0b751a8fd4c
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f48b2ea6ea980d47a5000b48b2ea400000d4795bdd46a459a0000000228100014788a04aa980d47a5
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787349050984) c46tll c46tlr
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbdd4035271c05500d49bf2dd4035271c05500003032dee6a454caf7b9a915329a700000c0d5348000c1a000a00014280029a8f50a2aa60019346f7bd22cba92ab403522f6ead00d48bdbaa6001934405b9a91532
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789152189353) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd435226a3c0030000), (unpackWindows 11 3 5 0x17bdcb7b80b7baa6554ef7516ea0154a9a40028000), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787349050984) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789152189353) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 15744773287
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a9e0341a9554780d06a500010688a068f4800684800000008a0400000d0695a52868368f0aaa1a0da3c552868368f00028006828000000004000001a0d100015468368f14f48006848
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x154a00d07b7a5280341edc05500d07b701540000c0de9900003032aa80341edc0029a0d50a53d2000246a94780064c12a9e001930554780064c1000a000142a8f4800091a
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2836692534949) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a068340030000), (unpackWindows 11 3 5 0x14a5154a1554a51eaa3caa780aaa3d2a7a40028000), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2836692534949) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 15744773327
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155693ed11914c9f69300154693ed122961a4fb44000a001a4a0002c9f6928000000004000001a4f1000001693c401514c9f6930
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa8bed27a50000fb49e54aa880d27a54b220349e9400049e22815452001a541914800695000000008a0400000d2795
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376822225732) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19148000a1a000a693d428002da4f50a545200028692c8c9f64c92aa200193252c880064c92aa327d9324002800050a
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22963ed28bf0154034a2fe29600d28bf0154fb4a2fc05500003036452693d969514da4f65a6453693d96a29a0000303
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448639526490) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290837764005) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127d9f6900d2b49e693c0030000), (unpackWindows 8 3 5 0x4b22554629600aa6452a8a40028000), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376822225732) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448639526490) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290837764005) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 15744773347
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5ac9f8ab1ab220349e94002c9f8aa900000349e54000000228100012788a04aa880d27a55452001a560b561a4fc44ad58693f1100028006928000000004000001a4f1000154693f1119148006958
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5600d28bf0154034a2fcb5600d28bf01540000c0cb5a9a4f662ad6a693d98a29b000030364520002c680029a4f50a54520002c6aac880064c9ad6b27e2ac4aa880064c9000a000142805a9a4f662
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780285217457) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a4693c0030000), (unpackWindows 12 3 5 0xad6a5ad405ad5912aa35ab0b5600aa6452a8a40028000), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780285217457) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 15744773367
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1514c9ec950b45327b2540055324fc448a6cc93f110002c9ec950000a001a4a00551a4fc44000000004000001a4f1000000c93c40229b1a4fc44
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa880064c94da2001932536880d27a52aa2f649e95368bd927a500000349e540003d92795b452001a560000000228100012788a04aa880d27a5
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448611965272) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1514b24fb32b452c93ecc8002c9f8a2a5452693eccad149a4fb32000ac93d4295148000b1a4da327b1324002800050a000a693d42ad148000b1a
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a324f6638a68c93d98e29b3d928bf0168693d98e29a1a4f6630154034a2fe29b00d28bfb45327e296805500003038a6c0000c0c0553d928bf
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448689502810) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732503655625) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf648069324f349f27b00030000), (unpackWindows 8 3 5 0x8a6c9b44aa880aab452a8a40028000), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448611965272) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448689502810) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732503655625) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 15744773387
noncomputable def c51tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5496865937950014a3964de5400014000658a0000561071628005286593795000004de6101414a553798409000001964c200000000000080000006101820000001c593080096954de61024
noncomputable def c51tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x29525379c59a1a5494de716686a13564ce59a0a5497983966869525e60e59a0a549593396686952564ce59a0a5490001966800529c5937951525a7164de5469524000659a0a84d59339668
noncomputable def c51tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372022440156756) c51tlll c51tllr
noncomputable def c51tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14a5583964c94969560e5932525a5401964c9452954ce5932525a5533964c940000006593150000107164c5400004060850154968e5937a100000000085010000164c21404529500659325
noncomputable def c51tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x25a55e60e256452956107095914a5564ce256496955933895914a55e60e256496a14de60d4114a540006256496a14ce5933525a55e7164c9452a14ce5933514a8537983504969500018959
noncomputable def c51tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90801946596133) c51tlrl c51tlrr
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1418302119556) c51tll c51tlr
noncomputable def c51trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x69524659368e8a5493964da3a2952400006869a54900001a1a29524659368e800051964ca0a00014e5932828000500000a0a14a55379c256496954de70959000158406282800057164ca0a
noncomputable def c51trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5280000180d525a0000060369525e61069c8a54959379a726952564de69c8a84d59379a626a13564de6988a5494de61a3a29525c59368e9a5497164da3a69525379868e8a54979841a72
noncomputable def c51trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463208890817082) c51trll c51trlr
noncomputable def c51trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x549690716553c014a79c5954f005298396553d525a60e5954f005290716553d525a0065954f005293396553d525a4de60e4300529e610706c00055937982b005280196553d525a4ce5954f
noncomputable def c51trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1525a7164ce7b84d69c59339ee135a1964ce7b54968e59339ee135a3964ce7b2952564de61ada5495937986b00529e610855d525a798421575496964de718d525a1964ce7b
noncomputable def c51trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372023520236879) c51trrl c51trrr
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2038695427) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165568322144601) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x59379379c61071379879c59071660e59339600659c5933964c659379841e60e593398406000180000), (unpackWindows 12 3 6 0x25a8452a154968969514a55a84d2a134014a69524a549000140000), c51t⟩
theorem c51tlll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlll.values = true := by
  decide +kernel
theorem c51tllr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tllr.values = true := by
  decide +kernel
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372022440156756) c51tlll c51tllr (by decide +kernel) c51tlll_closed c51tllr_closed
theorem c51tlrl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlrl.values = true := by
  decide +kernel
theorem c51tlrr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlrr.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90801946596133) c51tlrl c51tlrr (by decide +kernel) c51tlrl_closed c51tlrr_closed
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1418302119556) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trll.values = true := by
  decide +kernel
theorem c51trlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trlr.values = true := by
  decide +kernel
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463208890817082) c51trll c51trlr (by decide +kernel) c51trll_closed c51trlr_closed
theorem c51trrl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trrl.values = true := by
  decide +kernel
theorem c51trrr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trrr.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372023520236879) c51trrl c51trrr (by decide +kernel) c51trrl_closed c51trrr_closed
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2038695427) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165568322144601) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 15744773427
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1586445fd0000000228101586c4fb719da800646065d6001b1a005619117bc2b1e0322b118fa8006420000000004000001b13100000a001b0c0ace80d8acc
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ebd000030301580362f3c0029b1360a65d6000346805600003032b3a0322354acb80065e100000362654acb80d89ad2b1e0322354002800060a
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103162497) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd8362603200030000), (unpackWindows 7 3 5 0x5674acb958f0158cbac0028000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103162497) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 15744773447
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x351e540551a916e400000008a0400051e228101546a45ad00551a8fccc000000004000001a8f100000a001a8a15348006a58
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500d49bf54d20002c6805500003039a6c0000c0c002800050a2ab203522f4aa680d48c52aa600193440029a8f50a
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732695447461) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a86a3c0030000), (unpackWindows 5 3 5 0x15530154a9a40028000), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732695447461) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 15744773487
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a9e0341a9555780d06a500010688a06af4800684800000008a0400000d0695ad6a6836af0aaa9a0dabc556a6836af00028006828000000004000001a0d10001546836af14f48006848
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x155a80d07b7ad6a0341edc05500d07b701540000c0de9900003032aaa0341edc0029a0d50a53d2000246ab5780064c12a9e001930555780064c1000a000142aaf4800091a
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2978426455717) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a068340030000), (unpackWindows 11 3 5 0x15ad555a9555ad5eaabcaa780aaabd2a7a40028000), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2978426455717) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 15744773567
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa980d47a52d9a03522f4000000228100014788a0400000d4795016c6a476d00551a8fdcc000000004000001a8f100000a001a8a15348006a60
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b1a8f6ef016c6a45bbc05500003039a700000c0c05500d49bf54d20003068002d1fbb2a2aa60019344002800050a000a6a3d428002d23bb5a
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783429748933) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd435226a3c0030000), (unpackWindows 6 3 5 0x5b15530154a9a40028000), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783429748933) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 17024773207
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc4003d0f3033cc0000c430c0cc3033000000003000003000cc0
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f30cfc3cc2cf308c003cc00830c200cf4c33d0c00b30c2
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 18304773247
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150693d9a2b5400cad4446ae001a58005400cad44000000004000001a4f100000a001a480b5400cad44
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6b27b2a8405ac9ecaa12d6b27b2a8400000d2795ad50693d9a0000000228100012788a04002c9ecaa1
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778490410600) c57tll c57tlr
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaa22001952eb5400d28bf2a22001952c05400d28bf01500000c0f57c00003032d50034a2fcb5a9a4f43246ae000306805a9a4f432000a000102aa8d0006ba92a340349f76a8d00d27dd000a693d02ab5a9a4f432
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725044194217) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a4693c0030000), (unpackWindows 11 3 5 0x15468a8d2357ad6a5ad405ad6a82d5002a00028000), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778490410600) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725044194217) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
