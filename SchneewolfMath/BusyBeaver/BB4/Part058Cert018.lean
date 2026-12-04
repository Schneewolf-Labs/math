import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2129M : Machine 4 := unpackMachine4 190709367
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf4ccc00c403df300c0c0003c00fc00f0c
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33e03f80c303c83f203f4c323cc803e
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 190709527
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc8ff203f8c3230f40fd0ff4cf2
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 190709547
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c30ff4c320fc803130f4cfc0003c003ff00fd
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 190709567
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c3f20ff4c3203f803130f4cfc0003c003ff00fd
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 254709207
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c4000f000c3d
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 5438709207
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030f0c00f30f4c320003c0000c40fe
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 7998709207
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033cf323cf4c3203fbcc000c43000003c00fc00c3d
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 11838709207
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0c0c0c30f0cc3203f80310003c0030f4003
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 15678709207
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3d0003c0000c4c32
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 16958709207
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f80fe0f0cc3d0003c0000c4c32
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 18238709207
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc03f3fb0fe33f800330c8c3df0f40310003c00c0c40fe
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fffc3cf0cfc330ff0ff
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 22078709207
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f8ffe0f0cc3d30c80310003c000fc40fe
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 24638709207
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3d0003c0000c4c32
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 446709207
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0cc3230f4f3d3ccbcc0ff003000003c00fc00031
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 510709227
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf310c0f7c0313f330003103cc7c00cf3c30f000000030000c0f00f0cc
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf3c3f03f80cfef33f833f2ccfc830320fcf73f3dcc0c800fe
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 510709267
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf40f310c0f4fccc00000f0003c3300031
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf0c33f30c00fe0cfcbc03ef0cf80cfe
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 2) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 2) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 2) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 510709327
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf303fc00003c00fc0000c
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf23fc80fe3cf4c3200c433130f4f32
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 510709347
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cc00003c00fc03fc0
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333c8ff203f8c320cc4c3d3cf4f32
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 510709527
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff203f8c3200c433130f4cf2
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 510709547
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff8cf23ff4c323fc8c3d00c4331f3f0000f003c3cfff0cfd
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 574709267
noncomputable def c2149tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd7da000a570003de3c95c6b5a000a5717af8002d54febe000b553ed6800295c000f97678800038af1e20000f5767881b258000100000000004000558000100fe960000400f258057d44
noncomputable def c2149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd7f4000aeb40005e283826b64000aeb40003b3cb9d000a000aeb7ed90002bad00000008a057afbb2ed64febeecbb593faf8aaed643c962abb5917af8aaed643c96ecbb5900005e3cb9d
noncomputable def c2149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001638236) c2149tll c2149tlr
noncomputable def c2149trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd7f55767eea4bd65d9fbad7f40157ee80790aaecae92f40157eea4bd55d9fba0000015e25bed9000058ad7f40001628002800058a00011e5ce0800067973826b6400016280003b2ec9e
noncomputable def c2149trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d5d974b3c960155dac0000af140301e557657c807965d95f20001976500d7af80576eafebe015dbab5f680576ca6b5a015db2bed680576ca92f4000ab780790af15f2
noncomputable def c2149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3710153236410) c2149trl c2149trr
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62030722) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xecf2f1e65d9abb2015c02a8af1765c2ab80010000), (unpackWindows 14 3 5 0x3fafaf5fd7f525ebed935b201e5afb7ed6b5ad3c96001c0028000), c2149t⟩
theorem c2149tll_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tll.values = true := by
  decide +kernel
theorem c2149tlr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tlr.values = true := by
  decide +kernel
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001638236) c2149tll c2149tlr (by decide +kernel) c2149tll_closed c2149tlr_closed
theorem c2149trl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149trl.values = true := by
  decide +kernel
theorem c2149trr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149trr.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3710153236410) c2149trl c2149trr (by decide +kernel) c2149trl_closed c2149trr_closed
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62030722) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 574709287
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130f7fc03030f0c3303cc00003c00fc00fc0
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f003cc0f0c33cc80f23cf4c320cc80fe
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 574709327
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33fc00030c0c3303cc00003c00fc00fc0
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cc80f203f8c3230f433d3cf4332
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 574709347
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc03030f0c3303cc00003c00fc00fc0
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cc80f203f8c3230f433d3cf4332
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 574709367
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc03030f0c3303cc00003c00fc00fc0
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c03e03f80c30cc8f320cf4f3d30c80f2
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 574709427
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3f03fc030f0cc00003c00fc03cc0
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cc80f203f8c3230f433d3cf4332
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 574709527
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3f03cc00f03f000003c003303fc0
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fc80fe03c83323cc8cf23cf4c3d0cf40313ff3ffc0cc4c32
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 574709547
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff003130f0f3c33f3cc03f03f000003c003303fc0
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cf3203c83f20ff4c320cf4f3d03f4332
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 574709567
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3f03fc030f0cc00003c00fc03cc0
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cc80f203f8c3230f433d3cf4332
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 638709207
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c303f8c323cc800330f7fc000c7f000003c00f300f3d
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 766709227
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c4f0ccfc330003130033c00c0000300003c00030cc
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f3003f8c0fecc0f43032cc0cbc0fe
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 766709247
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d0c0f40031f00c4c03dfc03030cc00000f0003c033f0cc
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc00fef03f803f3cc3c8f0f20c0cb30320c3cbf0f2
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 766709267
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f430cc000c4f00c0000330003c003f00c
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc00fe0c3cff0f2f00c830323c3c8c03e
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 766709327
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3230f4f3d3cc830c3333f000003c00f300031
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 766709347
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f203f8c3230f433d3cf4f32
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 766709367
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe03cc03e3cf4c323cc833e
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 766709527
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff203f8c3200c433130f4cf2
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 766709547
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fcc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 766709567
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3203f83fe3ff00310003c0033f0c3d
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 830709207
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3203f83fe30f4cfd0003c0000c4ffd
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 4734709207
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f8cfe0fccc3d0003c0000c4c32
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 6014709207
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00cc3f3003cc3203f80310003c0030f4cfe
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 8574709207
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0fcc0fe30c8f3233f8c3dff00031fc00000f000300f300f3d
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 16254709207
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc3fe03f8cfe3ff8cfd3ff40310003c0030f4c32
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 17534709207
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03f8cfe0fccc3d0003c0000c4c32
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 18814709207
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30cbc3203f8c3d0003c0000c7c3d
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 22654709207
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffc0fe33f8ffe0fc4c3d0003c0000c4c32
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 25214709207
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff83f330f4c320003c0000c40fe
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 6078709207
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33f3fb0fe33f803330c8c3df0f40310003c00c0c40fe
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fff3cfccff3003f0cf
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 11198709207
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3d3cf7cc00003c00fc00031
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3c0f300f833e03f83f3
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 12478709207
noncomputable def c2179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c4c3df0f7cc00003c00fc03fc0
noncomputable def c2179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cccfe30c8f3203fbcfe
noncomputable def c2179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2179tll c2179tlr
noncomputable def c2179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3fcfff3003fcf33ccff3333cc3f3
noncomputable def c2179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0c3cf0ffc3fccf
noncomputable def c2179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2179trl c2179trr
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179tll_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tll.values = true := by
  decide +kernel
theorem c2179tlr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tlr.values = true := by
  decide +kernel
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2179tll c2179tlr (by decide +kernel) c2179tll_closed c2179tlr_closed
theorem c2179trl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trl.values = true := by
  decide +kernel
theorem c2179trr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trr.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2179trl c2179trr (by decide +kernel) c2179trl_closed c2179trr_closed
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 16318709207
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4c3d0003c0000c7c3d
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe03f8cfe0ff83f3
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 17598709207
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f80fe0fccc3d0003c0000c4c32
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 18878709207
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3203f8c3d0003c0000c7c3d
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 23998709207
noncomputable def c2183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fe0fcccff30f4c320003c0000c40fe
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2183t⟩
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  decide +kernel
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 25278709207
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff30f4c320003c0000c40fe
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 1086709227
noncomputable def c2185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3d6cbcf510055b2f3d1cd62979c50c30f58af3d440001799c40358a0000408000000004000558000100c3d600004000558af3d1c
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ce2281015779c59a30f5de7166800000008a057ac0002a5c7af4015f130abd4597c4c7af5165f1317ac4e2ca5c
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737929428044) c2185tll c2185tlr
noncomputable def c2185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4597996000a0001628002de6758a0000015e6597ac00087d1d61e000aeb4002ce2cbadd61f38b2eb57ac4e287d1
noncomputable def c2185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ebd32f38e32af42bce38debd0af38e32af4cbce38c0000af3383d61f79c56897ac00579be5eb1165e6f800032f3383
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3678505272738) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099821) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x459700aecbcc579de719c59799c0010000), (unpackWindows 8 3 5 0x7af455e97ac6b0fc3d602ac0028000), c2185t⟩
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tll.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlr.values = true := by
  decide +kernel
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737929428044) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trl.values = true := by
  decide +kernel
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trr.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3678505272738) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099821) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 1086709247
noncomputable def c2186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccfc330f3ccfcf33f00c00000f00003f00f0cc
noncomputable def c2186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fdf00f4303dcc0f7c0313ff33ffcc000c40f31
noncomputable def c2186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c2186tll c2186tlr
noncomputable def c2186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f23c3cbf0f20cfc83032f0ff4cffdf3ff73032
noncomputable def c2186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3f03f803f33cfcffff20ffcb3ff23ffc800fe
noncomputable def c2186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2186trl c2186trr
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2186t⟩
theorem c2186tll_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tll.values = true := by
  decide +kernel
theorem c2186tlr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tlr.values = true := by
  decide +kernel
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c2186tll c2186tlr (by decide +kernel) c2186tll_closed c2186tlr_closed
theorem c2186trl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trl.values = true := by
  decide +kernel
theorem c2186trr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trr.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2186trl c2186trr (by decide +kernel) c2186trl_closed c2186trr_closed
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 1086709267
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f833f20ffc8303d000c40f310c0c83fcc3cf300fcc3c33000003c0000fc00cf30ffcc
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff303fcc3ff30cfccf0f300fccf3f333ffbc3fe03ff803fe303fbc0fe30ffbcffe
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 1086709327
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3003c00003c00fc03fc0
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fccf3233c8ff230f4f3dff300310cc4c32
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 1086709347
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333c8ff203f8c320cc4c3d3cf4f32
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 1086709527
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff203f8c3200c433130f4cf2
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 1086709547
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7c3c0003c000f03cfc
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff8cf233f4ffd30c8ff2
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 4990709207
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf33f83fe3ff8c3d30c80310003c000fc40fe
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 6270709207
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03333f8ffe0fccc3e30f4c3203c4000f0000310fc40fe
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 8830709207
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7fc000c7f000003c000c03cc0
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0fcc0fe3cf4c323cc8cfe
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 12670709207
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40f10fc4c3df303fc00003c00fc00031
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3330fcc0cf03f8cfe3cc8c3e3cf8ffe
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 16510709207
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0ff80fe33f8ffe3ff4c3d33f40310003c000fc4c32
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 17790709207
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffc0fe33f8ffe0fc4c3d0003c0000c4c32
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 19070709207
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f8cfdf3f4c320fc4c3d0003c0000c7c3d
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 22910709207
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffc0fe33f8ffe0fc4c3d0003c0000c4c32
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 25470709207
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffc0fe33f8ffe0fc4c3d0003c0000c4c32
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 1214709227
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe69e000b2d40000002281000a000b2d4fcd0002b643c78016755231e0059d548f34000ad923188b35e4c01e22cd7930f188b35e4ce6ac00014200000000100015a00004034f68000100000e2cd789007e0059d54
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231e0b359eb01f82cd67acf1e0b359eb8c639ace3c8078e6b38f23c639ace3c80000b354838f340166afb9a780006aa3f340166af8002800068a8f340029f6400066a938200000166a58003e6b38f2
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1085821462489) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb22cd40010000), (unpackWindows 12 3 5 0x8c7878f007e479a3f3518c4f1880f1e69e001c0028000), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1085821462489) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 1214709267
noncomputable def c2202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe03fb0fecff83f230f4c323f30000f000ccc00c703e
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2202t⟩
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  decide +kernel
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 1214709327
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3f203f8c3230f4f3d3cc8fcc0c30cccf300000f003f00ff00031
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 1214709347
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fccf303fc00003c00fc00c0c
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83f203f8c3230f433d3cf4f32
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 1214709367
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f33cc00003c00fc03fc0
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe03cc3f23cf4c323cc833e
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 1214709527
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff203f8cf20cc4c3d30c83f2
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 1214709547
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fcc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 1214709567
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fccc320fc80fe3ff00310003c0033f0c3d
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 1278709207
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330c80fe00c4000f000c3d
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 1281917227
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f4c320030000f000031
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 1281917247
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f4c320030000f000031
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 1665917267
noncomputable def c2212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc033f003303cc00c033000000c00f000f00
noncomputable def c2212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4c31f0c403dfc300310c3330c3c33031
noncomputable def c2212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2212tll c2212tlr
noncomputable def c2212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332fcf40320cf733d3cf7032
noncomputable def c2212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc30ccc303cb0f2030fcc3
noncomputable def c2212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2212trl c2212trr
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2212t⟩
theorem c2212tll_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tll.values = true := by
  decide +kernel
theorem c2212tlr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tlr.values = true := by
  decide +kernel
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2212tll c2212tlr (by decide +kernel) c2212tll_closed c2212tlr_closed
theorem c2212trl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trl.values = true := by
  decide +kernel
theorem c2212trr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trr.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2212trl c2212trr (by decide +kernel) c2212trl_closed c2212trr_closed
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 1729917267
noncomputable def c2213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf033cc0003300c3c03f000000c00f000cc0
noncomputable def c2213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73313cc7f3100c7031cc30f0cfc30331
noncomputable def c2213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2213tll c2213tlr
noncomputable def c2213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb03230c83323cf7f3df0f433dccf4032
noncomputable def c2213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3033f0cf030f0c3c3c8cf2f3c8cc3
noncomputable def c2213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2213trl c2213trr
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2213t⟩
theorem c2213tll_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tll.values = true := by
  decide +kernel
theorem c2213tlr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tlr.values = true := by
  decide +kernel
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2213tll c2213tlr (by decide +kernel) c2213tll_closed c2213tlr_closed
theorem c2213trl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213trl.values = true := by
  decide +kernel
theorem c2213trr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213trr.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2213trl c2213trr (by decide +kernel) c2213trl_closed c2213trr_closed
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 1793917267
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00c30330c303200cf4003200cc8003d0003000310c30000000c000f0000f300303d
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 1857917267
noncomputable def c2215tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c2215tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33c0c0c3300c3303cc00030c0c
noncomputable def c2215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c2215tlll c2215tllr
noncomputable def c2215tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4c31fc30031c0c7c31
noncomputable def c2215tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf7c3d00f703d30f433d
noncomputable def c2215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2215tlrl c2215tlrr
noncomputable def c2215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2215tll c2215tlr
noncomputable def c2215trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f32fcc8332c0c8c32f0cb332
noncomputable def c2215trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fc030c0f00333cbcf2000cc03
noncomputable def c2215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2215trll c2215trlr
noncomputable def c2215trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03ccc3fc0c0c3c30fcc3
noncomputable def c2215trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333ff0f0c3f30f3c3c0cf
noncomputable def c2215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2215trrl c2215trrr
noncomputable def c2215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2215trl c2215trr
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2215t⟩
theorem c2215tlll_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tlll.values = true := by
  decide +kernel
theorem c2215tllr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tllr.values = true := by
  decide +kernel
theorem c2215tll_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c2215tlll c2215tllr (by decide +kernel) c2215tlll_closed c2215tllr_closed
theorem c2215tlrl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tlrl.values = true := by
  decide +kernel
theorem c2215tlrr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tlrr.values = true := by
  decide +kernel
theorem c2215tlr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2215tlrl c2215tlrr (by decide +kernel) c2215tlrl_closed c2215tlrr_closed
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2215tll c2215tlr (by decide +kernel) c2215tll_closed c2215tlr_closed
theorem c2215trll_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trll.values = true := by
  decide +kernel
theorem c2215trlr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trlr.values = true := by
  decide +kernel
theorem c2215trl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2215trll c2215trlr (by decide +kernel) c2215trll_closed c2215trlr_closed
theorem c2215trrl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trrl.values = true := by
  decide +kernel
theorem c2215trrr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trrr.values = true := by
  decide +kernel
theorem c2215trr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2215trrl c2215trrr (by decide +kernel) c2215trrl_closed c2215trrr_closed
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2215trl c2215trr (by decide +kernel) c2215trl_closed c2215trr_closed
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 2497917267
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0cf00c8c3203cc03100f7c000000c000030c3d
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 1793917287
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3100f7cc0003030c3c03f000000c00f000cc0
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030c0c0c330c83320cf4f3d00c8f32
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 2113917287
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3200cc0310003c000030c3d
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 2433917287
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc030c0c0003c000033c0c
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3c803303cb0f233cb033
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 1281917327
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f4c320030000f000031
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 1281917347
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f4c320030000f000031
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 1665917367
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03cc000303000000c00f000f00
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf32030c03200f4c3d3cf4c32
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 1793917367
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0003030c3c03f000000c00f000cc0
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f32030c03230f433d3cf4c32
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 1857917367
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f30000c0c30f000000c00f003f00
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c303030cc3230f4f3d00c8f32
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 1793917387
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0003030c3c03f000000c00f000cc0
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf32000c0c300c8c3230f433d3cf4332
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 2113917387
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3200cc0310003c000030c3d
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 2433917387
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3203c803330300310003c000030c3d
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 1793917427
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3303cc000f0f000000c00f003f00
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f32030cf3d00f4c3d0cf4c32
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 1281917447
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff0cbc3d30c80cf30c4031c0c403c0003c00c0f0c3d
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 1281917467
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f4c3200f0000f000031
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 2113917487
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccf30ccc32f0c80cf30f4031c0c403c0003c00c0f3c3d
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 1281917527
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0cfcf3f03c00003c00030003c
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf23fc8c3dfff00310cc4c32
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 1285117547
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c31f0c40f100f303c0003000f000031
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0380cf333fc3230f7c3d30c8c0e
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 1288317547
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30f4c32303b03103c403c0003c0000c70f1
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 1301117547
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3230380310003c0000f00f1
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 1310717547
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc32303800f00c40f10003c0000f0c3d
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 1317117547
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3230f80310003c0000f00f1
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 1320317547
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c703c0003c0000f0031
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cc3ef0f4c32f0cbc3e
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 1323517547
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c703c0003c0000f0031
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cc3ef0f4c32f0cbc3e
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 1333117547
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff80cf30f8c3d30c8cfe03c43fc00c403c0003c0003f03f1
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 1342717547
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3230f80310003c0000f00f1
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 1285117567
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c80ce30f00310003c0000f0c3d
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 1294717567
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3203c80ce30f00310003c0000f0c3d
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1301117567
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf003c30f3f000003c000c03cc0
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20338c3200c4c3d3cf4f32
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 1317117567
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c80fe30f00310003c0000f0c3d
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 1320317567
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c80fe30f00310003c0000f0c3d
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 1323517567
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c803130f7c3dc0f0c3c0003c0000f3c3c
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcfe033cccff0f80fe33cbcf230f8cfe
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 1326717567
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d00c4c31f0c703c30f3c00000300000f3c3c
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf303fc0f033c0fe33f8cf2f0c80f2f3cbcfe
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 1333117567
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff0c3cf0f03c00003c0000f0cfc
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe033c0fe33f83fe33c83f230f4c3203c8ff2
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 1339517567
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff80cf0fc8c3203c80fe00c4cfc3ff003c0003c0030f0c3d
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 1793917587
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf32030cc320cf4f3d0cc803100f033c3300000f003f00f300c3d
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 2433917587
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fcc0cf0fc8c3d30c80f33ff0cfc0ff003c0003c0003f0031
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 2945917207
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf30c833d3cf4f3200f7cc000c43000003c00fc00c3d
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 3009917247
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf403313ccc7f331fc030003100000f0003c033c031
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c00c3f030c00cfcc0c830f20c0f7303d0c0cbf0f2
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 3009917267
noncomputable def c2255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2255tll c2255tlr
noncomputable def c2255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccc3f3c80c3c30fcc3
noncomputable def c2255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2255trl c2255trr
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2255t⟩
theorem c2255tll_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tll.values = true := by
  decide +kernel
theorem c2255tlr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tlr.values = true := by
  decide +kernel
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2255tll c2255tlr (by decide +kernel) c2255tll_closed c2255tlr_closed
theorem c2255trl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trl.values = true := by
  decide +kernel
theorem c2255trr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trr.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2255trl c2255trr (by decide +kernel) c2255trl_closed c2255trr_closed
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 3009917287
noncomputable def c2256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7f0c00c7cc00003c00fc03c0c
noncomputable def c2256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f403d0cc4f31fcc703d
noncomputable def c2256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2256tll c2256tlr
noncomputable def c2256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc323cf7f3d30c8f32
noncomputable def c2256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ccc3cc0c0c3c30fcc3
noncomputable def c2256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2256trl c2256trr
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tll_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tll.values = true := by
  decide +kernel
theorem c2256tlr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tlr.values = true := by
  decide +kernel
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2256tll c2256tlr (by decide +kernel) c2256tll_closed c2256tlr_closed
theorem c2256trl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256trl.values = true := by
  decide +kernel
theorem c2256trr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256trr.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2256trl c2256trr (by decide +kernel) c2256trl_closed c2256trr_closed
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 3009917387
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7f0c00c7cc00003c00fc03c0c
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f403dccc4f31fcc703d
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2257tll c2257tlr
noncomputable def c2257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc0ff30cc0f033f0c3f3c80c33cc8f3dfcf4c3233c8cc3
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  decide +kernel
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 3009917467
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d30f403dc0f7c3d00c7c3cfcf3f000003c00f300331
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3030ccc3033ff3233cbc32fcf4c323ccbcf2
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 3009917487
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf703d0cc403d30f7c3cfcf3f000003c00f300031
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3030ccc3033ccf2f00cc323cf7f3d3ccbf03
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 3073917207
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80c330c833d3cf433200f7cc000c7f000003c003300c3d
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 3137917207
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0c0c0c33cc8f3d30c800330f403100f7f000003c00f30033d
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 3585917247
noncomputable def c2262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3033cc3cf300fc000000f00000f00f0cc
noncomputable def c2262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f4303d303f4003d3ff30003103cc7c03d
noncomputable def c2262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2262tll c2262tlr
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3ff33ffccf3f33c3cc33f303fcc3ff20c0c833f233ff4c3fdf0ff40ffdf3ff400f3
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2262t⟩
theorem c2262tll_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tll.values = true := by
  decide +kernel
theorem c2262tlr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tlr.values = true := by
  decide +kernel
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2262tll c2262tlr (by decide +kernel) c2262tll_closed c2262tlr_closed
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 3585917287
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000aab400700028d55da40001224000000228100011d88a06d248002a9d01560146db0abb0a3bc486aec28ef1200558000100000000004024938000100000028ec4016d58051b6c
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xabb00029476aec000a51c0000051dbb00000155c5d76900557275da401476ec0028a3b58a2ada28ed78ad24800038201571de1b656d5c7786d9000a0001629ab68a3b5e2
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3102845446357) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x147601440010000), (unpackWindows 10 3 5 0x1abb15765da4d5b4ab6adab015769240028000), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3102845446357) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 3585917447
noncomputable def c2264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff3c3c0003c000f03cfc
noncomputable def c2264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3d0cc403dc0f7c3d
noncomputable def c2264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2264tll c2264tlr
noncomputable def c2264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333c8ff203ccc32cff4ffdfff7c32
noncomputable def c2264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0fccff3ffccccf
noncomputable def c2264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2264trl c2264trr
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264tll_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tll.values = true := by
  decide +kernel
theorem c2264tlr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tlr.values = true := by
  decide +kernel
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2264tll c2264tlr (by decide +kernel) c2264tll_closed c2264tlr_closed
theorem c2264trl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264trl.values = true := by
  decide +kernel
theorem c2264trr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264trr.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2264trl c2264trr (by decide +kernel) c2264trl_closed c2264trr_closed
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 3585917487
noncomputable def c2265tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14b742563816000008158cd34000020563351000000958c20000000000008016247000002000052c0000080000008158d114
noncomputable def c2265tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x117958e05554015a5638153d00d7958e05555d5890000991d00000000214040000563085012dd580000242400050000992d
noncomputable def c2265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1421636623756) c2265tll c2265tlr
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4638157a3c00118e05637b0003638157a3c00058e05636b2dd5800958d2c52dd000096570003638158dec00058e03da2f000000099485cb756002652270001400002c29d592000095650052d58e03dd5d589000007020001425632c2800000025634b
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77309449573) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x958d58e08e0540095000080000), (unpackWindows 8 3 6 0x14b74b75600044000d0052dd589000140000), c2265t⟩
theorem c2265tll_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tll.values = true := by
  decide +kernel
theorem c2265tlr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tlr.values = true := by
  decide +kernel
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1421636623756) c2265tll c2265tlr (by decide +kernel) c2265tll_closed c2265tlr_closed
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77309449573) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 3585917547
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40310cc403df0f3cfc0003c000f03ffc
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f30fcc0cf30c8cf233f43fd3ff4ff2
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 3656317207
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f4c3dc3f43f10003c0000c403d
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f33fcc0f330c8cce3f38cf3
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 3659517207
noncomputable def c2268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03bffd00c8c320ff73fdf0f40fdc3f4ffd
noncomputable def c2268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2268tll c2268tlr
noncomputable def c2268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce03cf0f30f3b3cec338ccef338fce
noncomputable def c2268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcfccff3ffccccf
noncomputable def c2268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2268trl c2268trr
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2268t⟩
theorem c2268tll_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tll.values = true := by
  decide +kernel
theorem c2268tlr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tlr.values = true := by
  decide +kernel
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2268tll c2268tlr (by decide +kernel) c2268tll_closed c2268tlr_closed
theorem c2268trl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268trl.values = true := by
  decide +kernel
theorem c2268trr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268trr.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2268trl c2268trr (by decide +kernel) c2268trl_closed c2268trr_closed
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 3662717207
noncomputable def c2269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403dc0c43f10003c0000c73f1
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3ff7ffd30c83fdf0f40fdc3f73fd
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2269tll c2269tlr
noncomputable def c2269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3cc3f3cfcf0f33f3bfce03cccf3
noncomputable def c2269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c2269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2269trl c2269trr
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2269t⟩
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tll.values = true := by
  decide +kernel
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tlr.values = true := by
  decide +kernel
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269trl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269trl.values = true := by
  decide +kernel
theorem c2269trr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269trr.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2269trl c2269trr (by decide +kernel) c2269trl_closed c2269trr_closed
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 3678717207
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c0cf03ccc0e333800f30f43f100f40310003c0003c4c32
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 3688317207
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff4c3df0f70fd0fc403d0003c0000c703d
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3f33fcc0cf3ff80f3fff4c3233f8cf3
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 3691517207
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cb3fdc3f43fd3ff7c3dc0f4c3d0fc4000f00003100f40fd
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccfffcc0cff33c3f333cfcf3fff8cfef3f8ffe03ccff3
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 3694717207
noncomputable def c2273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403dc0c43f10003c0000c73f1
noncomputable def c2273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3ff7ffd30c83fdf0f40fdc3f73fd
noncomputable def c2273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2273tll c2273tlr
noncomputable def c2273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3cc3f3cfcf0f33ffbffe03cccf3
noncomputable def c2273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c2273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2273trl c2273trr
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2273t⟩
theorem c2273tll_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tll.values = true := by
  decide +kernel
theorem c2273tlr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tlr.values = true := by
  decide +kernel
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2273tll c2273tlr (by decide +kernel) c2273tll_closed c2273tlr_closed
theorem c2273trl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273trl.values = true := by
  decide +kernel
theorem c2273trr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273trr.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2273trl c2273trr (by decide +kernel) c2273trl_closed c2273trr_closed
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 3713917227
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f4303df00c40031300c4003d3c333c00c0c330f00000003000030033f0cc
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033fc0f3003ccc0f30033f33f23cfc803f20c0cb30320cfcbf3f2
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 3713917287
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f20c0c803f20c0f4003dc00f7303d000c4f0ccfc33030cc00000f000cc3330031
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc033cc0cff003fc0f33003c00cfc03cff3f2003cf33f2f0fc833f23cfc8c0f3
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 3713917327
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3f203ccc320cf4f3d3cc803d3330031f300000f003f000c30c3d
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 3713917347
noncomputable def c2277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fc80f330c833d3cf4f3200f4ccc00c7f000003c00f300c3d
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2277t⟩
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  decide +kernel
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 3713917487
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f4003dc00f4303dfc3f0003100000f0000c3f3c031
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cf00ffc03c00cffcfc800f3cc0c803f23cfcbc0f3
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 3713917527
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0fc8ff203ccc320cc403d30f4cf2
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 3713917547
noncomputable def c2280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3033c3f20ff4c3203cc03100f4cfc0003c003ff0c3d
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2280t⟩
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  decide +kernel
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 3713917587
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fcc0cf0fc83fd30c80f330f403100f4cfc0003c003ff00fd
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 3845117207
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c800e00c4000f000c3d
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 3848317207
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c800e00c4000f000c3d
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 4363517207
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00c30330c0332000c8303200038303d000c4003d0c30000000c000f0000f300033d
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 4427517207
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f43c3d000f43cc0000c4303d3cc00fc000cc00f0000000030000f00030c0
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30033c03030000c0c030030c0332000380c32000c830320f0c80c0e
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 4939517207
noncomputable def c2286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2286tll c2286tlr
noncomputable def c2286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cf38fce333bcce0f3bfce
noncomputable def c2286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf3fcfff3033fccf
noncomputable def c2286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2286trl c2286trr
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2286t⟩
theorem c2286tll_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tll.values = true := by
  decide +kernel
theorem c2286tlr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tlr.values = true := by
  decide +kernel
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2286tll c2286tlr (by decide +kernel) c2286tll_closed c2286tlr_closed
theorem c2286trl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286trl.values = true := by
  decide +kernel
theorem c2286trr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286trr.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2286trl c2286trr (by decide +kernel) c2286trl_closed c2286trr_closed
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 5067517207
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0cf30c800e03cc03d30f7c000000c0000c4032
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 3918717207
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 4238717207
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 4302717207
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
