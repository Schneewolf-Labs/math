import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2291M : Machine 4 := unpackMachine4 4366717207
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7cc000c403d3c03f000000c00f000cc0
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030c0c0c33cc800e00c8c320cc830e
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 4430717207
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 4942717207
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cf1f3c4c3dc0c40f10003c0000c70f1
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff038033003b00e303b033
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 5070717207
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03303cc3f330f4c320003c0000c400e
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 3861117207
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c800e00c4000f000c3d
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 3864317207
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c800e00c4000f000c3d
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 4251517207
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfc03cc000c43000000c00f000f00
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30e030cf323cf403230c800e
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 4443517207
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df30003100f4f000000c00f003f00
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c303030c00e00c8c323cc830e
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 3934717207
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 4254717207
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 4318717207
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 4382717207
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e000c0c30cc8f323cf403230c800e
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 4446717207
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 4261117207
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fc00cc0f3003000000c00f000f00
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f833e030cc3230f433d3cf4f32
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 4389117207
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc000c4f000000c00f003f00
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f833e030c3320cf4f3d30c8f32
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 4453117207
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c303030c03e3cf4c323cc833e
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 5093117207
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033cc3200f80f300c403d0000c00f000c3d
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 3880317207
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfc0fbc3200f80cff0f4c3130f40310003c00c0c4c32
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 3883517207
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c803e00c4000f000c3d
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 3950717207
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c7c3130f40310003000f003031
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333cc03f0c803ec0f80cf
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 4398717207
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e300cc3d0003c0000c4c32
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 4462717207
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc83c3d00cf4303d000c4003d030f430c00cc00f3000f00000000c000f0003f0003cc0
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c000f0303c00c300c0c33030330c0c030000c3003000f80c320f0c80332030f83c03
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 4590717207
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30ccc3d0003c0000c4c32
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 4974717207
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe30c803ec0f8ffdfff43fd03f70fdcff7032
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c3cccf3f3cfffe30cf3fef3f83fe3ff80f3
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfffccc0ff03cccf
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 5038717207
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fe300f800fe000f8c0320c0cb003e0c0f70031300f4f000000033000000c7303d
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cfc033f300f0033cc0cfcc3cf30330c3ccc3fe00ffb03fe0c0cc300f
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 5102717207
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30ccc3d0003c0000c4c32
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 3893117227
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12b489f493c4ad2000a4f005489f493c4ad2fa3e8c00003e8fa300152fa3e8c0054800293c0152013e8c169900003080000013e8c12b480001000000000040005480001002a640000c212b4804fa30
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d1f48a52a5627d229569589f48a55a56000a29400280028a52a56000a29400289f48a5000027d0a056993e8f35000000008a05699004f3504ad347d24f0a99004f3502a64fa3cd4000051f4281
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22768732476) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x600027c62a56fa3d269695be8f49a2a56013d268a95800049a5a560001269695804f49a4ad347997252b489e65c9015347997252b480065c95a5747d229405480065c901522799724002800048a
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12b4be9162f4ad201458bc054be9162f0000fa4585c002be8f4d20000014585c054805162f5a5947d1f1800651f47c62a5947d1f18a9609f47c65a580009f1800609f47c65a5827d1f18002804f4d2
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727460095942) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727411804325) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x28fa09f47d1e013c0010000), (unpackWindows 6 3 5 0x1695952b4ad202a40028000), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22768732476) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727460095942) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727411804325) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 3893117247
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc40031f00c40331f0300f00c00000f00000303f00c
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c003ec00f800cfcc0c830f20c0f7303d0c0cbf0f2
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 3893117327
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e033cc320cc4c3d33c8c0cf0300c00003c000030031
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 3893117347
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e033cc3d30c8cf2f0300310003c000300331
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 3893117467
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c4e000a2d005389b28b4000001364a0000364d928014e000a2d0f13804d920014ed936480f138000100000000004000538000100014e0136480f13b64d920
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x89e226c9e74002c9b279d89e20009e7400289b279d29e226c9e7400049b2281000a0009e740000002281014f26ca2d0f13c9b28b4000026c8a04a78800279d
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036036810932) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x29d126c9afa27449b26be29d026c9afa27409b26be001426c9af8a7400026be89d00009af8a78800038a89e326c9e74002800038a89e20000e2800500026be
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14ed93d11cf13b64f4470000d93d45c053804f4473c4e013d11ca78b64d3ca89e2d934f2a278804d3ca000a0134f28a78804d3ca000ad934f28000004f517
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1419454142) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719618516893) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x24d909b26c9a01340010000), (unpackWindows 6 3 5 0x227894f13c4e029c0028000), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036036810932) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1419454142) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719618516893) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 3893117527
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff03c00003c000303c3c
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff200f8c3200c433130f4cf2
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 3893117547
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00c43310f03c3c0003c000303cfc
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033cff23ff4c3233c803e
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 3893117567
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc0f03c3c0003c000300cfc
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfe0ff8ffe0fc8ff230f4c3233c803e
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 4152317207
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033cc3200f8c3e03c4c3d0003c0000c40fd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 4280317207
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dff0003103c7f000003c000c03cc0
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e0f0c03e03f4c323cc8c3e
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 4472317207
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f4f3df303fc00003c00fc00031
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c3030f0c33e3cc803e30f8f3e
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 4792317207
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303e30c803e0ff40fd33f4ffd3fc4cf10fc40310003c0003c4c3d
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033fffe0fccccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 3899517227
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d3033c0c0003000f000031
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0f80cf333fcf2f0c80f233c803e
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 3899517247
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cb0f200fb03130f4c0c0003c0000c4c32
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 3899517327
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c803e30300310003c000030c3d
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 3899517367
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f200f80310003c003030c3d
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 3899517427
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f200f80310003c0030f0c3d
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 3899517447
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f7c3c0003c0030f0031
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333c03e03c8cf2f3cb03e
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 3899517467
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f7c3c0003c0030f0031
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333c03e03c8cf2f3cb03e
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 3899517527
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8ff200f8c3200c433130f40f2
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 3899517567
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff80cf00f80f20fc80fe30f4ffc00c4c3c0003c0033f0c32
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 3899517587
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f200f80310003c0030f0c3d
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 4286717207
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf00f8c323cc833e30f7cc000c43000003c00fc00f3d
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 4478717207
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0c0c0c30cf8f3200f80033cf403130f7f000003c00f300c32
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 5185917207
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d0003c0000c4c32
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 5368317207
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c803d30f40fd00c40f10000c00f0003f1
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c003030c3c333f83fe00f8c3e03f8ffe
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 5505917207
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d0003c0000c4c32
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 5569917207
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d0003c0000c4c32
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 5633917207
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7cc000c403d3c03f000000c00f000cc0
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c3003c30f3cc800300c8c320cc8303
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 5953917207
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003cc3d0003c0000c4c32
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 6145917247
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc7331c303c0c0003c000300031
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff3c8033f0f4c3233c800f
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 6145917447
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f31f0c4331ccc7c3c00c40c00003c00c303031
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03c0cfc33fcf200cfc32f0f4c3233c800f
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 6145917467
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc4c3d0cc73313cc7c3c00c40c00003c00c303031
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff3c803330cbc3233c800f
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 6145917547
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00ccc3233c800f30f40310cc40c00003c00f0f0cfd
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 6213117207
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f100c70310003000f000c31
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00f30cbc32303b00f
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 6216317207
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c03330c8c0e003c0f1c3c40310003c00c0c4c3d
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 6219517207
noncomputable def c2353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4ff10fc73f1ffc703103c7c000000c0000c70f1
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380ce30c800ec03bffd00cb3fdf0f43fd3ff7032
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f303cf0f333ccfceff383ce333bccecf38033
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00f3fcfff3c03cccf
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2353t⟩
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tll.values = true := by
  decide +kernel
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 6245117207
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e00cc00f03c4c3d0003c0000c4c32
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 6248317207
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f70310003c0000c7c31
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00ff0c8c3e00cf00f
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 6251517207
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4c3df0f70310003c0000c40f1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00f30f8033003c0cf
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 6273917227
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d30300310003000f003031
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00ff0c80f2c3cb00f
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 6273917247
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c03303cb0f2003f03130f4c0c0003c0000c4c32
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 6273917287
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f4c32f0300310003c003033031
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc0cc00f33cbcf200cf00f
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 6273917327
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3203c803330300310003c000030c3d
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 6273917347
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf4ccc00c403df300c0c0003c00fc00f0c
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3003c30f0fc803330c8f3203c8333
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 6273917387
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c3d0003c003030c32
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 6273917427
noncomputable def c2363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c3d0003c0030f0c32
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2363t⟩
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  decide +kernel
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 6273917447
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f40310003c0030f3031
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00f03cb0f200cf00f
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 6273917467
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f7c3d30c80310003c0030f3031
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00fc3c8033003c0cf
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 6273917527
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cff200cc00f30c80f200c433130f4cf2
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 6273917547
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3f3003c3f230c80f200cc0fd00c4c3d33f0000f000c3c3ff03fd
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 6273917587
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c3d0003c0030f0c32
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 7681917207
noncomputable def c2369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32033cc3d3cf4c32fc03cc00003c000c00031
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2369t⟩
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  decide +kernel
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 8961917227
noncomputable def c2370tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a0009d112b48a2c7444ad20009d1169745919302d5d16464c2ab480027445a5c01464c169700003082d5c0000c212b48000100000000004000548000100aad20000400b570051930
noncomputable def c2370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb558a2c8a55a56c8b2294b5580028a5000a000a29569580028a55a5628b22940000002281000028b0a06ab4b22c744016a28b1d112b4b22c744016ac8b1d10000322c281
noncomputable def c2370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934681290564) c2370tll c2370tlr
noncomputable def c2370trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5a560001268b55800049a000ac8b235405ab2325b9000a28b2354002800048a4ad2c8c96e6ab48a325b9016a28c96e405a80065b94ad200196e6ab480065b94ad228c96e6ab4b2325b9
noncomputable def c2370trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ab4c59162f016b16458bc05a805162f4ad201458beab4805162f4ad316458bcb55c5914ca0000014585cb5580514ca000b1646ac969580514ca5a5716453280004591617
noncomputable def c2370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671423154) c2370trl c2370trr
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778918086821) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22c88051645828b00010000), (unpackWindows 7 3 5 0x2d4b55ad2baad295a40028000), c2370t⟩
theorem c2370tll_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tll.values = true := by
  decide +kernel
theorem c2370tlr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tlr.values = true := by
  decide +kernel
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934681290564) c2370tll c2370tlr (by decide +kernel) c2370tll_closed c2370tlr_closed
theorem c2370trl_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370trl.values = true := by
  decide +kernel
theorem c2370trr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370trr.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671423154) c2370trl c2370trr (by decide +kernel) c2370trl_closed c2370trr_closed
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778918086821) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 8961917247
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc7c03100cc7f00c00000f0003c0300031
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff0f20033f30320c0f7303d0c0c830f2
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 9025917267
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf033cc0003300c3c03f000000c00f000cc0
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73313cc7f3100c7031cc30f0cfc30331
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2372tll c2372tlr
noncomputable def c2372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb03230c83323cf7f3df0f433dccf4032
noncomputable def c2372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3033f0cf030f0c3c3c8cf2f3c8cc3
noncomputable def c2372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2372trl c2372trr
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372trl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372trl.values = true := by
  decide +kernel
theorem c2372trr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372trr.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2372trl c2372trr (by decide +kernel) c2372trl_closed c2372trr_closed
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 9089917267
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccc3f3c80c3c30fcc3
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 9217917267
noncomputable def c2374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c2374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf403dc0f4c3dccc4f3130c7c310cc7f31
noncomputable def c2374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2374tll c2374tlr
noncomputable def c2374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f32fccb0f230cbc323cf7f3dc0cb332
noncomputable def c2374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f30f033f0cf003f00fc30ccc3f30c30f
noncomputable def c2374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2374trl c2374trr
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2374t⟩
theorem c2374tll_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tll.values = true := by
  decide +kernel
theorem c2374tlr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tlr.values = true := by
  decide +kernel
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2374tll c2374tlr (by decide +kernel) c2374tll_closed c2374tlr_closed
theorem c2374trl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374trl.values = true := by
  decide +kernel
theorem c2374trr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374trr.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2374trl c2374trr (by decide +kernel) c2374trl_closed c2374trr_closed
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 9345917267
noncomputable def c2375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03030c3303cc030333003c03c000000c000c03f00
noncomputable def c2375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100f4331ccc4f31c0c4c313c33f0c00c7c31
noncomputable def c2375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2375tll c2375tlr
noncomputable def c2375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc32ccc8f3dfcf433d30f7c3dccf7032
noncomputable def c2375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3033f0cf030f0c3c3c8cf2f3c8cc3
noncomputable def c2375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2375trl c2375trr
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375tll_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tll.values = true := by
  decide +kernel
theorem c2375tlr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tlr.values = true := by
  decide +kernel
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2375tll c2375tlr (by decide +kernel) c2375tll_closed c2375tlr_closed
theorem c2375trl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375trl.values = true := by
  decide +kernel
theorem c2375trr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375trr.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2375trl c2375trr (by decide +kernel) c2375trl_closed c2375trr_closed
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 9409917267
noncomputable def c2376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2376tll c2376tlr
noncomputable def c2376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccc3f3c80c3c30fcc3
noncomputable def c2376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2376trl c2376trr
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2376t⟩
theorem c2376tll_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tll.values = true := by
  decide +kernel
theorem c2376tlr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tlr.values = true := by
  decide +kernel
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2376tll c2376tlr (by decide +kernel) c2376tll_closed c2376tlr_closed
theorem c2376trl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376trl.values = true := by
  decide +kernel
theorem c2376trr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376trr.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2376trl c2376trr (by decide +kernel) c2376trl_closed c2376trr_closed
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 9537917267
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c31c0c4c31fc33c0c3c30031f303f003303c000000c003c00c0c
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc32fcf733d3cf7032f0f703d30f7f31ccc4f3100f433d
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0c0c3cc0fc030c0cf03c00fcf2000f0f23ccbf3233c8c03
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cf0ffc3f0cf0c3cc0ff03c00f330fcc3c03f30f
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 9665917267
noncomputable def c2378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2378tll c2378tlr
noncomputable def c2378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccf3f3c80f3c3cfcf3
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2378t⟩
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tll.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tlr.values = true := by
  decide +kernel
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378trl.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378trr.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 9729917267
noncomputable def c2379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2379tll c2379tlr
noncomputable def c2379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccf3f3c80f3c3cfcf3
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2379t⟩
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tll.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tlr.values = true := by
  decide +kernel
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trl.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trr.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 9857917267
noncomputable def c2380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf703d30f7c3d3cc7f31c0c4331ccc403d
noncomputable def c2380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2380tll c2380tlr
noncomputable def c2380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0f233cbcf230cb3323cf7f3dc0c8f32
noncomputable def c2380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff03cf0f33cfcf3303ff0f
noncomputable def c2380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2380trl c2380trr
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2380t⟩
theorem c2380tll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tll.values = true := by
  decide +kernel
theorem c2380tlr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlr.values = true := by
  decide +kernel
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2380tll c2380tlr (by decide +kernel) c2380tll_closed c2380tlr_closed
theorem c2380trl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trl.values = true := by
  decide +kernel
theorem c2380trr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trr.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2380trl c2380trr (by decide +kernel) c2380trl_closed c2380trr_closed
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 10177917267
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7800029a5000029b8a040004d74695000a000a69405b800284c000000004000548000100bc1200004000000002281
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28a6ba5f0000ba34e0c0000053717016e014d70c00034e73832de000012280028053bba0000739ce0c00051a7383
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d7400a6ba34535d1a769ce739c0010000), (unpackWindows 4 3 5 0x16e5bc00028000), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 9089917287
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc40331c0cc7c331fc030003100000f0003c0330031
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033fc0030033f00cf0c3cb30f20c0f7303d0c0cbf0f2
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 9473917287
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d00c4331f0f7cc0f033f000003c003303f0c
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0c3cc0c0c3033ff3233c833230cbc323ccb003
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 9729917287
noncomputable def c2384tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3313ccc7f30c000c730313c033f00c00000f000fc000f30c
noncomputable def c2384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33d0c0c8333dcccf4f33dfc0f4033d0c0f7303d3c0f7c33d
noncomputable def c2384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2384tll c2384tlr
noncomputable def c2384trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf30033c0cf3f33ccfcf3ff3cbc0330c3cbf0f20f3cbc0f3
noncomputable def c2384trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff33c3ccfcf33cfccffc33c0ccf0c33f30cf3c33fcccf
noncomputable def c2384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c2384trl c2384trr
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2384t⟩
theorem c2384tll_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tll.values = true := by
  decide +kernel
theorem c2384tlr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tlr.values = true := by
  decide +kernel
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2384tll c2384tlr (by decide +kernel) c2384tll_closed c2384tlr_closed
theorem c2384trl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trl.values = true := by
  decide +kernel
theorem c2384trr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trr.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c2384trl c2384trr (by decide +kernel) c2384trl_closed c2384trr_closed
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 9793917287
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc7f00c00000f0003c0300031
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033fc0330033c30f2cc0f43032cc0cbf0f2
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 10113917287
noncomputable def c2386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333f0c3333cc00003c00fc03c0c
noncomputable def c2386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d30c7c310cc7c3d
noncomputable def c2386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2386tll c2386tlr
noncomputable def c2386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf2f0c8f32fccbcf2
noncomputable def c2386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333f00fcccc0f3c3cf30f
noncomputable def c2386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2386trl c2386trr
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tll_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tll.values = true := by
  decide +kernel
theorem c2386tlr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tlr.values = true := by
  decide +kernel
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2386tll c2386tlr (by decide +kernel) c2386tll_closed c2386tlr_closed
theorem c2386trl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trl.values = true := by
  decide +kernel
theorem c2386trr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trr.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2386trl c2386trr (by decide +kernel) c2386trl_closed c2386trr_closed
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 8961917327
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2033c33130f4c323033c0c0003c000030031
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 8961917347
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3233c80310003c00f030331
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 8968317367
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3310c0f7333100cc433313ccc40031300c4f00c00000f000fc033c031
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf3c03bf00e0033ff0f20c03830f20c0cb30323c3cb300e
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 8990717367
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3233c8c0e00c43310003c00f030c3d
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 8997117367
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3233c8c3e00c43310003c00f030c3d
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 9000317367
noncomputable def c2392tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0009e74b14800279d000027a8a0629aaa6a64c00000008a040002a6a2818a6a27a993229a800263c016a27a99322938000100000000004000538000100016a00098f005aaa6a64c
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1314aa6a9c5000a0000e28002aa6a9c52c5227aa71531489ea9c52c52a9aa714058aa6a4b18a62a9a92c405889ea4b1016200092c629880024b18a6227a92c400289ea9c5
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311172994973) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c520132358002bd4c8d6000a0132358b14cd53aaa4c53354eaa8b14804c8d64c52f54eaa8002bd53aaa2c52f54eaa8b14804faaa4c520000e28002804faaa4c52013eaa8002cd53aaa
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x58cd535278a63354d49c058bd535270162013d49e298804f5278a62f54d49c000004f5170000f54d45cb14cd4c8d64c52f532358002cd4c8d64c5335323580004d53517
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761481447638) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761417171850) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1354dea9804f54d427a80010000), (unpackWindows 6 3 5 0x229880b14c5258a40028000), c2392t⟩
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tll.values = true := by
  decide +kernel
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311172994973) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761481447638) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761417171850) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 9019517367
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f0cfc30cccf300c0c0003c00fc03c0c
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe033c03e30f833e03c8cf23cf4c323cc83f2
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 9022717367
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3233c8c3e00c43310003c00f030c3d
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 9473917387
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f0c00c43313303cc00003c00fc03c0c
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c80c3303c3320cf4f3d30c8f32
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 10113917387
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4ccc00c4331f303c0c0003c00fc03f0c
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f0c3ccf23cf4c323cc83f2
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 9473917427
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7f3c00c43313303cc00003c00fc03c3c
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf0cc8f323cf7f3d30c8cf2
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 10113917427
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cfc00c4331f303c3c0003c00fc03f3c
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccf3cc8cf23cf7f3d30c83f2
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 9089917447
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28002cb5001127eaf14bfa8000589000127ea257f558002c9d017e000ab90000000228100000000402ab38000100015a00004000000b32281
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb993f5fc0003f57e232fea01664bc0003f57e73000a0167f280003f51403003927eaf77f558000382000a0001a280000059917
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25647327189) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x24fd00591665993c0010000), (unpackWindows 5 3 5 0xbf2febfaac0028000), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25647327189) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 9473917447
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b558002b9d000188eae74bda800058900000008a040000af2281000127e2254003c757d20000f7d5f480056800010000000000402ab38000100000efc4748005e8002adc
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbda805792f000b793f1dc0005f574030000fc4500c00047574030000015e45c0006ae8382000a0001a2bb558000382000a000aed405e8af27d5000188a0e080028057eca
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112176029) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1abeb11d49f8beaf1d5c02b8af27e23793c0010000), (unpackWindows 5 3 5 0xbd2f6bdaac0028000), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112176029) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 9537917447
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000aed4bba8000589000127e22577558002b9d0176000ab70000000228100000000402ab38000100015a00004000000af2281
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb793f1bc0003f114030000015e45cbba805792f0000842100c0004508403dd560000e08002800068a000a015f7280006228403
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25110194133) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24fc005715e4fc46f27e2288a1084200010000), (unpackWindows 5 3 5 0xbb2eebbaac0028000), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25110194133) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 9857917447
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f56ea5000a000b2d40005ad6ea5000127ea257f558002c9d0001ab5ba94000000228100002cc8a04056800010000000000402ab38000100017e000ab90bfa8000589
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4bf56b77000b993f5fc004dad6b772fea01664bc004c9fab470013ab5addc0005add4830001ab7520c0028059fcafd560000e08002800068a0000fd4520c0000059917
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25647327189) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x49fa00b2fd5b56b5ad61665993c0010000), (unpackWindows 5 3 5 0xbf2febfaac0028000), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25647327189) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 10113917447
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1df50f7194d00001c6506c74000500009b358572c00026c74585700000b090000143dc4c54000041941b1d000000002140400076506df240058400025db0014d00000200000000000080172c7000002000001cf7137c90000009b50501
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1cf71941fc00056d43dc871615c009b50bc00006506c90300000009b505c00076506507f00014009b8548000041b24702000140000342a15cb000007020077d065065b401df7194196d00001c4c91c0800003dc4c903
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1516286316381) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x50f71941b0026cf7196506426d43dc4dc65041941b50f000080000), (unpackWindows 6 3 6 0x58458578572c0007000140000), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1516286316381) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 10177917447
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000aed4bba8000589000127e22577558002b9d0176000ab70000000228100000000402ab38000100015a00004000000af2281
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb793f1bc0003f114830000015e45cbba805792f000094a520c0004529483dd560000e08002800068a000a015f7280006229483
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25110194133) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24fc005715e4fc46f27e2298a5294a40010000), (unpackWindows 5 3 5 0xbb2eebbaac0028000), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25110194133) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 8961917467
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d8a1e86bc016227a1af22d889e86bc016287a1af005880026bc0000000040005380001008b4e00004022d880026bc
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c5a27a1f1400289e87c52c5a27a1f14b16800279d000027a8a0400021ea281000a0009e75b16800279d
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c5af43e288b16804f8a26c5a013e288b16800038a2c5a87a1f15b16a1e87c5000a0000e29b16800038a
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b62f43d0de2d8804f4370162f43d0dc0003d0f517000a013e2a8002bd0f8aa0000013d45c058804f437
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861529696418) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706643909) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e87804f43d027a00010000), (unpackWindows 6 3 5 0x22d880b16c5a58b40028000), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861529696418) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706643909) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 9089917487
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f331f00c403313ccc7f03c00000f0003c0f00031
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff0030033c30f2cc0f43032cc0cbf0f2
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 9729917487
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33d0ccf4f33dfc0f4303d3c0f4033dfc0c4f33c000c7f00000000f0003c0f00331
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccffc33c30cf3c33c0ccfff3cff0f3033cc3cf2fc0c830f2fc0cc00cf
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 8961917527
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccf23fc8c3d00c433130c8ffcf3f03fcf0f0000f0003c033f3ffc
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 8961917547
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc80cf30c8cfd3ff4cf20cc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 8965117567
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce033cc3d30c8cf2f0f00310003c00c0f0331
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 8981117567
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfc03cc00003c000c00c3c
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf20338cce30c8f320cc4c3d3cf40f2
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 8990717567
noncomputable def c2412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccce0c3cf323cf4c3233c8331fcf0031f300000f003f00f0f0c3d
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  decide +kernel
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 8997117567
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3233c8cfe00c43310003c00f0f0c3d
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 9003517567
noncomputable def c2414tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0009e74b14800279d000027a8a0629bd2746cc00000008a04000526a2818a6e27d1b3229b80026bc016e27d1b322938000100000000004000538000100016e0009af005bd2746cc
noncomputable def c2414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ce93baa016200092d8002804fbaa2c520000e29314800038a000afa4eea8b14d2749c54c5349d271531489f49c5000a27d2714b1489f49c5000b49d2714002800038a
noncomputable def c2414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311172994973) c2414tll c2414tlr
noncomputable def c2414trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c520136378002be8d8de000a0136378b14ce93bd24c533a4ef48b14804d8de2c52fa4ef48b14804fbd24c52013ef48058d2744b6016227d12da29889f44b68a6349d12d9314be93bd2
noncomputable def c2414trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x58ce93a278a633a4e89c058be93a270162013e89e298804fa278a62fa4e89c000004f5170000fa4d45cb14ce8d8de4c52fa36378002ce8d8de4c533a363780004e93517
noncomputable def c2414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761482762462) c2414trl c2414trr
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377398625462) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x149d04fa4e937d26013c0010000), (unpackWindows 6 3 5 0x229880b14c5258a40028000), c2414t⟩
theorem c2414tll_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tll.values = true := by
  decide +kernel
theorem c2414tlr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tlr.values = true := by
  decide +kernel
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311172994973) c2414tll c2414tlr (by decide +kernel) c2414tll_closed c2414tlr_closed
theorem c2414trl_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414trl.values = true := by
  decide +kernel
theorem c2414trr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414trr.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761482762462) c2414trl c2414trr (by decide +kernel) c2414trl_closed c2414trr_closed
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377398625462) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 9006717567
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033cc3233c8cfe00c43310003c00f0f0c3d
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 9013117567
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 9019517567
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3fe3ff8ff230c8cf20fc8cfe
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 9022717567
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80cf3fc8c3233c8cfe0cc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 9473917587
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f0f3f3c00c4cc00003c00fc03cc0
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33c80c3033c3320cf4f3d30c8f32
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 10113917587
noncomputable def c2420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4ffc33f3cfcfff3fc0f0f3f000003c00f303f3c
noncomputable def c2420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03cc0cf333ccf20fc8c320cf4f3d3cc8ff2
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2420t⟩
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tl.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tr.values = true := by
  decide +kernel
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2421M : Machine 4 := unpackMachine4 10305917267
noncomputable def c2421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0f300f000000c00f003f00
noncomputable def c2421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f4f0c303030ccc30031
noncomputable def c2421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2421tll c2421tlr
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ccc3033c0c303cb0f2c30f33230c833200c833dccf4f3dc0c8f32
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2421t⟩
theorem c2421tll_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tll.values = true := by
  decide +kernel
theorem c2421tlr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tlr.values = true := by
  decide +kernel
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2421tll c2421tlr (by decide +kernel) c2421tll_closed c2421tlr_closed
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 10305917287
noncomputable def c2422t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c00cf0000c303200cc800c30c0f4030c000c430c000000f00000030033d
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2422t⟩
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  decide +kernel
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 10305917327
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf32030cc320cf4f3d0cc8031003030c3300000f003f00f300c3d
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 10305917347
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf32030cc320cf4f3d0cc8031003030c3300000f003f00f300c3d
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 10305917367
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0003030c3c03f000000c00f000cc0
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f32030c03230f433d3cf4c32
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 10305917387
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f30000c0c33f000003c000c00cc0
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003030c3320cf4f3d30c8f32
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 10305917427
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3303cc000f0f000000c00f003f00
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f32030cf3d00f4c3d0cf4c32
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 10305917527
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfcf0f3fc000f033c0f00cc0f303f000003c000300fc0
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf33c83323cc8ff23cf4c3d0cf40313ff3ffc0cc4c32
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 10305917587
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf32030cc320cf4f3d0cc803100f033c3300000f003f00f300c3d
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 10369917207
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80c330c833d3cf433200f7cc000c7f000003c003300c3d
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 10440317207
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf7303d00cf4ccf1303c40cf10c0f4c0313f30000313c30000003c00030c00f30000f1
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf0330c330eccc3800cfcc03b33320c03803320c0cb30320ccc8030e
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 10446717207
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4003d0c0f430c00000030003c0000031
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c00c30330c030e0c0c80332000380003
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 10453117207
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c30e030cf3230c8332003833d00c4c3d3300000f003f00f300f3d
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 10456317207
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c30e030cf3230c8332003833d00c4c3d3300000f003f00f300f3d
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 10462717207
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e000c0c30cc8f323cf403230c800e
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 10469117207
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc000c4f000000c00f003f00
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f833e030c3320cf4f3d30c8f32
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 10472317207
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d00cf4303d3c3c7f0f13c0f40031fc0c7f00000000f0000c30030f1
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c00cffccf80cc30c33c033e0ccf8f03efc0c80332fc0f8f33e
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 10478717207
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cb333d300c8033d0c0f7303d0ccf400310f300fcc00c3000000cc000f0003c300c03d
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccfcf30c0cc30f30c00cf0c30cc33ecc00cc03e0cccb333200cfb30c3
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 10497917207
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030c00f0c3c3323cf403230c8f32
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 10625917207
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80c330c833d3cf433200c4cc0f3003000003c00fc00c3d
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 10689917267
noncomputable def c2441tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b0ab26c84cac16c9b213170ab26c84c5c2a29b2132b0a800284cac1629b2132b0a8a6c84cac16000a1300038053b38000f364ece17058000100000000004000558000100ac16000040170a800284c
noncomputable def c2441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8560c9b26b40028a6c9d5856029b26b615800029ad2d6029b26b4b58326c9ad82e0000a6b4000327699d000a000a6b40005a68281016ac9da1300000002281000029da674b5800029ad
noncomputable def c2441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24304379980) c2441tll c2441tlr
noncomputable def c2441trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82e0014eaca1580053ab285600001628002800058a82e00001628002ced3aa2000029b8e08b58326c9d58560c9b2754002b26c9d52d6029b27561580a6c9d582e0c9b2754000326e382
noncomputable def c2441trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c2b364d90eb0acd93643ac17364d90d70a8053643ac2a014d90c05acd93643ac16014d90c00000537170001364dc5cb584d935da8561364eac8b5800535da00013b4d00c05a8053643
noncomputable def c2441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248496724658) c2441trl c2441trr
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248426310101) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x327614ed3b4e6c9805364d829b00010000), (unpackWindows 9 3 5 0x56155c2a02d615816b082e1582c0028000), c2441t⟩
theorem c2441tll_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tll.values = true := by
  decide +kernel
theorem c2441tlr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tlr.values = true := by
  decide +kernel
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24304379980) c2441tll c2441tlr (by decide +kernel) c2441tll_closed c2441tlr_closed
theorem c2441trl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trl.values = true := by
  decide +kernel
theorem c2441trr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trr.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248496724658) c2441trl c2441trr (by decide +kernel) c2441trl_closed c2441trr_closed
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248426310101) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 10689917327
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c0cf033f0c3303cc00003c00fc0000c
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc8cf2030cc3230f433d3cf4332
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 10689917347
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f033f0c00c4cc00003c00fc03cc0
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2030c3320cf4f3d30c8f32
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 10689917527
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cff03c3c33f3cc00f03f000003c003300fc0
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033ccf20cc8f323fc833d3cf4331fff003130f4c32
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 10689917547
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc7cfcf0f3f3cfff3cc03f03f000003c003303fc0
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc8cfd0cf4f3d3ff4f32
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 10753917207
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf0cc8f3d30c8f3230f7cc000c7f000003c00330033d
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 10817917207
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c303030cf3230c8332000c33d00c4c3d3300000f003f00f300f3d
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 10945917267
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000a6b60b800029ad00000008a05ad6800284c001229d21300000a7499d82da000a1300038053a384c16000a13170580001000000000040005580001006c1600004016d6800284c
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d680536c36b5a014db0d30580536c300013a4d20c000005371782da014db0d6d8000058a6b600001628002800058a6b60000a6b40000a6e38282e0000162809800535d2
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569810557357) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x14e8014c0010000), (unpackWindows 11 3 5 0xd6c16d841700260d6b56d6c16d4c1600240028000), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569810557357) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 10945917287
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000aab64d90002bb500000008a05af7800295c7bde000a5700000ab8a9d00122ae25500038055c404c9a000a551b2680001000000000040005580001007c9a00004024d7800295c
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef780577cb02640155b8e4d780577cb0000015605d32680577cb6bde015df2e4d9000068b6be40001a2c002800058a7be4000aed40000ab038200015c5520def9000068b
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853546834869) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x157001540010000), (unpackWindows 11 3 5 0xf7c9af949b20264f7bdaf7c9af4c9a00240028000), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853546834869) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 10945917327
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3000c3030cc00003c00fc03cc0
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc3230f433d3cf4332
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 10945917347
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c30cc00003c00fc03cc0
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc3230f433d3cf4332
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 10945917387
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0c3c03f000000c00f000cc0
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3203cc00f00c8c3230f433d3cf4332
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 10945917427
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc320cf4f3d0cc803130f0f3c3300000f003f00f300c3d
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 10945917527
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3f03cc00f03f000003c003303fc0
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf33c83323cc8ff23cf4c3d0cf40313ff3ffc0cc4c32
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 10945917547
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc3ff3fc030f0f3c3303cc00003c00fc00fc0
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c3323cc80f303f43fd30f433d3cf4c32
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 10945917587
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc320cf4f3d0cc803130f0f3c3300000f003f00f300c3d
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 11009917207
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc8f3d30c8f3230f7cc000c7f000003c00330033d
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 11080317207
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d0c0f4c0f1333c7303d000c43cc03f30030c000000f0003c300c031
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c00cfccc380cf33033f3332cc03803320c0cb30320ccc8330e
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 11086717207
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb30320ccf7303d00cf7333d000c43cc03f30030c000000f0003c300303d
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c00cf033ccccf33033f330e300cf300e0cccb33320cc38c0f3
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 11096317207
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403100f4cc00003c00fc03cc0
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf323cf4c320cc8c0e
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 11102717207
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf0e03cc00f0cc8f323cf403230c8c0e
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 11109117207
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03ccf3230c833230f833d00c4c3d3300000f003f00f300f3d
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 11112317207
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d00cf4303d3c3c7f0f13c0f40031fc0c7f00000000f0000c30030f1
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c00cffccf80cf30c33c033e0ccf8f03efc0c80332fc0f8f33e
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 11118717207
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3323c0f83032fc0f4033dfc0c800310c0f7f00000000f0000c300f03d
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c00cffc3cc0cf30c33ff0330c3ccf33e00cf8333efccf8f0f3
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 11141117207
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df30003130f7f000003c000c00cc0
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c00e30c83323cc80f3
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 11147517207
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f0cc8f323cf403230c800e
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 11157117207
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403130f4cc00003c00fc03cc0
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c00e30c83323cc80f3
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 11160317207
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403130f4cc00003c00fc03cc0
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c00e30c83323cc80f3
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 11179517207
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403130f4cc00003c00fc03cc0
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c03e30c83323cc80f3
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 11265917247
noncomputable def c2470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf30f0cc3f33033cc0f30003c000000f0000c3000fc0
noncomputable def c2470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f4033df0cf4c0fd03cc7c03d0ff30ffcc000c4303d
noncomputable def c2470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2470tll c2470tlr
noncomputable def c2470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcbcffd0c0c80332f0ff40ffdf33f403fd30ff4cffd
noncomputable def c2470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf03fcc3ff33ffcc33f33c3cc0cf33f3ccf3f3
noncomputable def c2470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2470trl c2470trr
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2470t⟩
theorem c2470tll_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tll.values = true := by
  decide +kernel
theorem c2470tlr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tlr.values = true := by
  decide +kernel
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2470tll c2470tlr (by decide +kernel) c2470tll_closed c2470tlr_closed
theorem c2470trl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trl.values = true := by
  decide +kernel
theorem c2470trr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trr.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2470trl c2470trr (by decide +kernel) c2470trl_closed c2470trr_closed
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 11265917327
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0cff0000cf033cc00f03f000003c003300fc0
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033ccf20cc8f323fc833d3cf4331ff3003130f4c32
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 11265917347
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccff03c0cfc33cc00f03f000003c003300fc0
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cf3233c8ff23cf4c320cc4c3d0cf4332
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 11265917527
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cff03c3c33f3cc00f03f000003c003300fc0
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033ccf20cc8f323fc833d3cf4331fff003130f4c32
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 11265917547
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00c7f3cff03c3cf3f3cc00f03f000003c003300fc0
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf203ccffd30c8f3d30f433d33f4332
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 11336317207
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf703d00c43f130f7cc03f03f000003c003303fc0
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3033ccf33f380f30fcc3323ccb3fdc3f43fd30c8cce
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 11352317207
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccce03cc3323cf4c323cc8c3d00c43f13300000f003f00f30033d
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 11368317207
noncomputable def c2477tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1000c7f0310c3c430c000000f000fc0003cc0
noncomputable def c2477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4f03dfc0f403f10f3c4fcf1ff3c4303d
noncomputable def c2477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2477tll c2477tlr
noncomputable def c2477trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8033e0ccf8f03e0c0cbf03200ccbf03e
noncomputable def c2477trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf0cffc33c00cf0c3f83cfe033cc30cf
noncomputable def c2477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c2477trl c2477trr
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2477t⟩
theorem c2477tll_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tll.values = true := by
  decide +kernel
theorem c2477tlr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tlr.values = true := by
  decide +kernel
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2477tll c2477tlr (by decide +kernel) c2477tll_closed c2477tlr_closed
theorem c2477trl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477trl.values = true := by
  decide +kernel
theorem c2477trr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477trr.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c2477trl c2477trr (by decide +kernel) c2477trl_closed c2477trr_closed
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 11393917287
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d333003130f4cc00003c00fc03cc0
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3c3f230c83323cc80f3
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 11393917327
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc430c3330cc00003c00fc03cc0
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f203cc3320cf4f3d30c8f32
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 11393917347
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3f203cc3323cf4c323cc8c3d33300313300000f003f00f30033d
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 11393917387
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7cc033300313c03f000000c00f000cc0
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f203cc30f30c83320cf4f3d00c8f32
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 11393917527
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3cfcf3cfc3f03cc00f03f000003c003303fc0
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c3f23cc8cf23fc8f3d30c8c3d00c43310cf4332
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 11393917547
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc033f0ffc3303cc00003c00fc00fc0
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f203cc3f330c83320cf4f3d0ff4f32
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 11393917587
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc033f0ffc3303cc00003c00fc00fc0
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc80f3033c3320cf4f3d30c8f32
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 11457917207
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fc0ff00cc00003c00fc03cc0
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fcc3320cf4f3d30c8f32
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 11585917247
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc40031f00c40331f0300f00c00000f00000303f00c
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cf303fcc0c00cf0c3cbf0f2cc0f43032cc0c80303
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 11585917267
noncomputable def c2487tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c2487tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33c0c0c3300c3303cc00030c0c
noncomputable def c2487tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c2487tlll c2487tllr
noncomputable def c2487tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4c31fc30031c0c7c31
noncomputable def c2487tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf7c3d00f703d30f433d
noncomputable def c2487tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2487tlrl c2487tlrr
noncomputable def c2487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2487tll c2487tlr
noncomputable def c2487trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f32fcc8332c0c8c32f0cb332
noncomputable def c2487trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fc030c0f00333cbcf2000cc03
noncomputable def c2487trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2487trll c2487trlr
noncomputable def c2487trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03ccc3fc0c0c3c30fcc3
noncomputable def c2487trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333ff0f0c3f30f3c3c0cf
noncomputable def c2487trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2487trrl c2487trrr
noncomputable def c2487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2487trl c2487trr
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tlll_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlll.values = true := by
  decide +kernel
theorem c2487tllr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tllr.values = true := by
  decide +kernel
theorem c2487tll_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c2487tlll c2487tllr (by decide +kernel) c2487tlll_closed c2487tllr_closed
theorem c2487tlrl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlrl.values = true := by
  decide +kernel
theorem c2487tlrr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlrr.values = true := by
  decide +kernel
theorem c2487tlr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2487tlrl c2487tlrr (by decide +kernel) c2487tlrl_closed c2487tlrr_closed
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2487tll c2487tlr (by decide +kernel) c2487tll_closed c2487tlr_closed
theorem c2487trll_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trll.values = true := by
  decide +kernel
theorem c2487trlr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trlr.values = true := by
  decide +kernel
theorem c2487trl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2487trll c2487trlr (by decide +kernel) c2487trll_closed c2487trlr_closed
theorem c2487trrl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trrl.values = true := by
  decide +kernel
theorem c2487trrr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trrr.values = true := by
  decide +kernel
theorem c2487trr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2487trrl c2487trrr (by decide +kernel) c2487trrl_closed c2487trrr_closed
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2487trl c2487trr (by decide +kernel) c2487trl_closed c2487trr_closed
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 11585917447
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x32d000029d40032dac1da9d46cd7d15755d406cd7dd5755d4000008ac1d6d400000800055d406cd7d00055d4000000000001006cd6700000100000ad000001000000883b55d40
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x65b31560e5e90000083adaca10000500002ab500019ac1daab5cb66b00002a9d0000000abaca10032dd560ed580000000002281065b3000005890000076abaca1
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3492167085400) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xab04030000076ab040300019000556ea0001983b556ea00019ac1d66ea000050000068acb66b00ab0ebacb66b00abaaf5cb66baeabaaf5cb66b00000382cb66baeab0eba
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xac1d68670032d00ab074f0032daeab074f0000083b55867065b3d575582f000191560eb370000000055817065b30005582f065b31575582f00019d560eb37
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2209154051) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 111823053448681) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xaeaba00abaac1daac1d6d57551575583b5500055aeab000ab0d560e1560e0000200000), (unpackWindows 6 4 5 0x19065b30032dcb66b0000500000), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3492167085400) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2209154051) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 111823053448681) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 11585917467
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323cf7f3d30f40310cc7c3df0f00c0f3003000003c00fc03f3c
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0030c0ccf23ccbf32f3c8c0f
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 11585917547
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f3f3ffc00c43c00003c000303c3c
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c303033ccf233f4ffd30c8ff2
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 11656317207
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0cc0e0c0cf0330f40f1c3c40310003c00c0c4c32
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 11659517207
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f100f703d00c70310000c00f0000f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cfcc0cf0330c8c0e0c0c0c3
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 11662717207
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3c0c0cf0c0cc0ec00f30330f40f1c3c40310003c00c0c4c32
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 11672317207
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cc32303830303c403d0003c0000c4c3d
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 11675517207
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf3038c32003830330f40f100f7c000000c0000c4032
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 11678717207
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc0e000c30303c4c3d0003c0000c4c32
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 11685117207
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8c3e0c0c0f10003c0000c4c3d
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 11688317207
noncomputable def c2498tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22bed1d4c38b6fb47530e22becdd4c388afb4c4f0e2dbed313c38b6fb37530e2dbe8053c388afb3c4f0e00568000100000000004022b380001008afa014f0e2dbecf13c38
noncomputable def c2498tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae2014d786db880535e1002d4c4f6e400b4dd4db9002d47536e400280029b50010014f6e5715800299d8ae200016251b88000589dc56000a67400b4f13db9
noncomputable def c2498tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2498tlll c2498tllr
noncomputable def c2498tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5789e27d7715e2789f55c5629e27d77158a789f505b629e27d6db8cdd45e18ae34751786db8d3135e1b6e33c4d7862b8d3135e18ae33751786db8d1d45e1
noncomputable def c2498tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc5629e233816d8a788cedc56000a33808d80028ce5c5629e233b7158000382000a0001a2816dba989f55c56ea627d7715ba989f55c560000e0971580028ce
noncomputable def c2498tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98216413685) c2498tlrl c2498tlrr
noncomputable def c2498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386071467489) c2498tll c2498tlr
noncomputable def c2498trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1715ba8eed2dc56ea3bb4b715e26eed205b629bbb49715e26eed205b789bbb4816dba988ce5c5629bbb49715ba988cedc5789e233816de2788cedc56ea6233b7158a6eed2
noncomputable def c2498trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x46e34c4dcbedb8d31372f46e33c4dcbedb8cf1372f8ae34c4dcbd1b8805372fb6e2014dcbc0003a8eb23000029b900c00000537178ae2014dcbe2b8cf1372f
noncomputable def c2498trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98174562002) c2498trll c2498trlr
noncomputable def c2498trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc5789ba91c08de26ea47023629ba91c16d8a6ea475c5789ba91edb8d1d472f5c5629ba91e2b8d1d472f46e33751cbedb8cdd472f46e34751cbf7158a6ea47
noncomputable def c2498trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114751dbc00b51d476f002d4c4ddbc0044dd476f002d3751dbc000626eb5b0000ea3ad6c08dba8ea475c56ea3a91f715ba8ea4705b6ea3a91c00b4f1376f
noncomputable def c2498trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98216372807) c2498trrl c2498trrr
noncomputable def c2498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386070161199) c2498trl c2498trr
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586422581454) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3a98c4f029e28ea4dd4a6273c4c029ba8ec4dc29b80010000), (unpackWindows 11 3 5 0xb6c08d8016b6e28dc62b8ee2b5c5600200028000), c2498t⟩
theorem c2498tlll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlll.values = true := by
  decide +kernel
theorem c2498tllr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tllr.values = true := by
  decide +kernel
theorem c2498tll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2498tlll c2498tllr (by decide +kernel) c2498tlll_closed c2498tllr_closed
theorem c2498tlrl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlrl.values = true := by
  decide +kernel
theorem c2498tlrr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlrr.values = true := by
  decide +kernel
theorem c2498tlr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98216413685) c2498tlrl c2498tlrr (by decide +kernel) c2498tlrl_closed c2498tlrr_closed
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386071467489) c2498tll c2498tlr (by decide +kernel) c2498tll_closed c2498tlr_closed
theorem c2498trll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trll.values = true := by
  decide +kernel
theorem c2498trlr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trlr.values = true := by
  decide +kernel
theorem c2498trl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98174562002) c2498trll c2498trlr (by decide +kernel) c2498trll_closed c2498trlr_closed
theorem c2498trrl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trrl.values = true := by
  decide +kernel
theorem c2498trrr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trrr.values = true := by
  decide +kernel
theorem c2498trr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98216372807) c2498trrl c2498trrr (by decide +kernel) c2498trrl_closed c2498trrr_closed
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386070161199) c2498trl c2498trr (by decide +kernel) c2498trl_closed c2498trr_closed
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586422581454) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 11694717207
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0f10c0f7c03100000f000000c400f1
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033cf3030033cf003cc0c8303ecc0f80303
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 11704317207
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033cc3230f830303c4c3d0003c0000c40fd
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 11710717207
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8c3e0c0c0f10003c0000c4c3d
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 11713917247
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0f0f20c0cf0330cb03130f4c0c0003c0000c40f2
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 11713917327
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c830330300310003c000030c3d
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 11713917427
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20c0c0310003c0030f0c3d
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 11713917527
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f23fc830330c80f200c433130f4cf2
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 11713917587
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20c0c0310003c0030f0c3d
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 11905917207
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303033cf3d30c8f32f3000310003c00fc00c3d
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 11969917207
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303033cf3d30c8f32f3000310003c00fc00c3d
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 12033917207
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc000c4f000000c00f003f00
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc8303030cc320cf4f3d00c8332
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 12225917267
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32fcf703230c833dccf4c3d00f703df0f4f3d
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccc0f3c3cc333ccccc3300cf033f0ccf33
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0f033f0cf0c3f30fc03cc0ff03cf0f
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 12225917467
noncomputable def c2511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c2511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d3cf3f3c00c4c3d
noncomputable def c2511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2511tll c2511tlr
noncomputable def c2511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0330ccff3230cbc323ccbcf2
noncomputable def c2511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c2511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2511trl c2511trr
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511tll_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tll.values = true := by
  decide +kernel
theorem c2511tlr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tlr.values = true := by
  decide +kernel
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2511tll c2511tlr (by decide +kernel) c2511tll_closed c2511tlr_closed
theorem c2511trl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trl.values = true := by
  decide +kernel
theorem c2511trr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trr.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2511trl c2511trr (by decide +kernel) c2511trl_closed c2511trr_closed
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 12296317207
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7f0f10c0f7c03100000f000000c430f1
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff3330033c0333cc0c8f00efc038f333
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 12312317207
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cbc0e0ccccf10003c0000c4c3d
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 12315517207
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f33038c32003bc0e30f4cf100f7c000000c0000c4032
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 12344317207
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cff3f8c32f0fbffe33f4ff130f40310003c0033c4ffd
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 12353917227
noncomputable def c2516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0330c0f3033000003000f003f00
noncomputable def c2516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f4f3100c4c31f0c7f31
noncomputable def c2516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2516tll c2516tlr
noncomputable def c2516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcf200cff3230cbc323cc8cf2
noncomputable def c2516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c2516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2516trl c2516trr
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tll_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tll.values = true := by
  decide +kernel
theorem c2516tlr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tlr.values = true := by
  decide +kernel
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2516tll c2516tlr (by decide +kernel) c2516tll_closed c2516tlr_closed
theorem c2516trl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516trl.values = true := by
  decide +kernel
theorem c2516trr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516trr.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2516trl c2516trr (by decide +kernel) c2516trl_closed c2516trr_closed
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 12353917247
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0310c0f7f00c00000f0003c0300031
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff3330033c0333cc0c830f2fc3c8f333
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 12353917287
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8303dcc0f7f00c00000f0003c0300031
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff3330033c03330c3cbf0f2f00ccf333
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 12353917327
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033cc3d30c8cf23033c0c0003c000030031
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 12353917347
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8cf20ccc0310003c00f030c3d
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 12353917387
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf00cc333003cc3d30cbc0c0003c0000c4cf2
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 12353917427
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4c3230f7c3d3cf7c3cfcf3f000003c00f300031
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033cc0ff03c33333c8033003c30f
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 12353917447
noncomputable def c2523tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x13d1560ed58ecd7dd5755d400013d000029d40013dac1da9d4ecd7d00055d400000000000100ecd6700000100000ad00000100ecd7d15755d40
noncomputable def c2523tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4f66baeabaaf5027b3d560e5e900009ac1daaf54f66b00abaaf50000500002ab50000000002281027b3000005894f66b00002a9d027b31560e5e9
noncomputable def c2523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1365084532056) c2523tll c2523tlr
noncomputable def c2523trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x83ad848300009ac1d6ee20000000ab04830000076ab84830000900055ec2000050000068a4f66b00ab0eba4f66baeab0eba0000983b55ee2
noncomputable def c2523trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d560eb770013d00ab074f0013daeab074f000091560eb77027b31575582f0000083b55c2700000ac1d6c27027b30005582f027b3d575582f
noncomputable def c2523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 350231) c2523trl c2523trr
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1396839328777090) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xaeaba00abaac1daac1d6d57551575583b5500055aeab000ab0d560e1560e0000200000), (unpackWindows 6 4 5 0x13d027b34f66b000090000500000), c2523t⟩
theorem c2523tll_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tll.values = true := by
  decide +kernel
theorem c2523tlr_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tlr.values = true := by
  decide +kernel
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1365084532056) c2523tll c2523tlr (by decide +kernel) c2523tll_closed c2523tlr_closed
theorem c2523trl_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523trl.values = true := by
  decide +kernel
theorem c2523trr_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523trr.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 350231) c2523trl c2523trr (by decide +kernel) c2523trl_closed c2523trr_closed
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1396839328777090) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 12353917467
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f32fcf7c3d3cf4c3200c7c3cfcf3f000003c00f300c3d
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c03333cbcf20ccfc0f
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2525M : Machine 4 := unpackMachine4 12353917487
noncomputable def c2525tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xecdbd15755d600013d1570ed580013dd570ed58ecdbd00055d600013d000029d40000000000100ecda700000100000ab000001000013dae1da9d4
noncomputable def c2525tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4f66d00ab8eba4f66daeabaaf54f66d00000382000050000058a00009ae1daaf500000000022814f66d00002a9d0000500002aad4f66d00abaaf5
noncomputable def c2525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4166864887700832) c2525tll c2525tlr
noncomputable def c2525trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xc3b55c2700000c3ad8483027b30000068b00000000558170000000ab04830000900055ec200009c3b55ee200009ae1d6ee20000076ab8483
noncomputable def c2525trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d570eb77027b31570e6eb027b3d570e6eb000091570eb770013d00ab874f027b300055c37027b315755c37027b3d5755c370013daeab874f
noncomputable def c2525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2921163815) c2525trl c2525trr
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1396850849189562) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xaeaba00abaae1daaeab800ab8ae1d6d575515755c3b5500055d570e1570e0000200000), (unpackWindows 6 4 5 0x13d027b34f66d000090000500000), c2525t⟩
theorem c2525tll_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tll.values = true := by
  decide +kernel
theorem c2525tlr_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tlr.values = true := by
  decide +kernel
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4166864887700832) c2525tll c2525tlr (by decide +kernel) c2525tll_closed c2525tlr_closed
theorem c2525trl_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525trl.values = true := by
  decide +kernel
theorem c2525trr_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525trr.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2921163815) c2525trl c2525trr (by decide +kernel) c2525trl_closed c2525trr_closed
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1396850849189562) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 12353917527
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff20cccc3200c433130f4cf2
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 12353917547
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cf33c8ffd30c8ff230f7ffc00c7c3c0003c00f3f0cfd
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 12353917587
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7f3c00c7cc00003c00fc03c3c
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f033c03330c8f3233c8333
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 12545917467
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c32f0f433130f4f3dfcf3cc0f0f3f000003c000300031
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003fcf2fcc8cf200cfc0f
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 12545917547
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfc0303cc00003c00fc03fc0
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83333ff4c3230f4f3d33f4f32
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 12616317207
noncomputable def c2531tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc40cf1333c4c03100000f000000c4c0f1
noncomputable def c2531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80ffd33ff4ccfdcc0f4c0fd033f4c3fd
noncomputable def c2531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2531tll c2531tlr
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033f3ff30033c0ff30cfcf33f30ffcf333300ccc33330cf3b300e0cc3b330e0ff3803f3
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c2531t⟩
theorem c2531tll_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tll.values = true := by
  decide +kernel
theorem c2531tlr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tlr.values = true := by
  decide +kernel
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2531tll c2531tlr (by decide +kernel) c2531tll_closed c2531tlr_closed
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 12645117207
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf30f8c323cc8f3e30f403103c7f000003c00f300f3d
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 12648317207
noncomputable def c2533tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbefb37530e22bed1d4c388afb4c4f0e2fbed313c388afb37530e2fbe8053c388afb3c4f0e00568000100000000004022b380001008afa014f0e2fbecf13c38
noncomputable def c2533tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f4c4f6e405bcdd4db9000a000a6d405b8053db9016f3c4f6e6fb880005895c56000a67400051c928100000008a040004dc92818ae20001627715800299d
noncomputable def c2533tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3281038167096) c2533tlll c2533tllr
noncomputable def c2533tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5629e27d77158a789f5bee337517862b8d1d45e1bee347517862b8d3135e1bee34c4d7862b8cf135e18ae2014d786fb880535e1bee33c4d7862b8cdd45e1
noncomputable def c2533tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb89bae98002ba8eba6dc560000e08002800068a000a29bae9b715ba989f52df6ea627d4b7de2789f55c5789e27d7715e2789f55c56ea627d57158000382
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789613873653) c2533tlrl c2533tlrr
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24647650745) c2533tll c2533tlr
noncomputable def c2533trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2df6ea623397158a6eed22df789e2339715ba988cedc56ea62338b7d8a788ce5c5789e23397158a788cedc56000a338b7d80028cedc5629e233b715e2788ce
noncomputable def c2533trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13751c5c00051d4717000029b920c0003a8e4830000014dc5d715ba8eed2dc56ea3bb4b715e26eed22df629bbb49715e26eed22df789bbb48b7dba8eed2
noncomputable def c2533trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3785353522898) c2533trll c2533trlr
noncomputable def c2533trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc5629ba91cb7d8a6ea478ae34751cbefb8d1d472f5c5629ba91efb8d31372f8ae33751cbefb8cf1372fbee2014dcbe2b8cf1372f8ae34c4dcbefb8cdd472f
noncomputable def c2533trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bcdd476f016f4751dbc002ba8ea5f016f3c4ddbc05bd31376fdc56ea3a91cb7dba8ea47dc5789ba91cb7de26ea475c56ea3a91c002e26ea5f
noncomputable def c2533trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586422540871) c2533trrl c2533trrr
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988892463) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319337678) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3a98c4f029e28ea4dd4a6273c4c029ba8ec4dc29b80010000), (unpackWindows 8 3 5 0x2df602defb8c571dc56b8ac0028000), c2533t⟩
theorem c2533tlll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlll.values = true := by
  decide +kernel
theorem c2533tllr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tllr.values = true := by
  decide +kernel
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3281038167096) c2533tlll c2533tllr (by decide +kernel) c2533tlll_closed c2533tllr_closed
theorem c2533tlrl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlrl.values = true := by
  decide +kernel
theorem c2533tlrr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlrr.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789613873653) c2533tlrl c2533tlrr (by decide +kernel) c2533tlrl_closed c2533tlrr_closed
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24647650745) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trll.values = true := by
  decide +kernel
theorem c2533trlr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trlr.values = true := by
  decide +kernel
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3785353522898) c2533trll c2533trlr (by decide +kernel) c2533trll_closed c2533trlr_closed
theorem c2533trrl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trrl.values = true := by
  decide +kernel
theorem c2533trrr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trrr.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586422540871) c2533trrl c2533trrr (by decide +kernel) c2533trrl_closed c2533trrr_closed
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988892463) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319337678) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 12673917227
noncomputable def c2534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cc303cc030333000003000f003f00
noncomputable def c2534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7f3130f7c31fc3003130c4f31
noncomputable def c2534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2534tll c2534tlr
noncomputable def c2534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303cbcf200ccf32fcf4c32f0cbf32
noncomputable def c2534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c2534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2534trl c2534trr
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2534t⟩
theorem c2534tll_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tll.values = true := by
  decide +kernel
theorem c2534tlr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tlr.values = true := by
  decide +kernel
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2534tll c2534tlr (by decide +kernel) c2534tll_closed c2534tlr_closed
theorem c2534trl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534trl.values = true := by
  decide +kernel
theorem c2534trr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534trr.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2534trl c2534trr (by decide +kernel) c2534trl_closed c2534trr_closed
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 12673917327
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03c833330c8c3d3cf4f323c3000c3033f000003c00f300031
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 12673917347
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c30ccc00c7cc00003c00fc00c0c
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0fc833303ccf320cf4f3d30c80f2
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 12673917387
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c333003c0f230c8f3200ccc3d3c30031f300000f003f003030f3d
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 12673917427
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf3cc8f3d30c80f200c4c3c3cf3f000003c00f300c3d
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 12673917467
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c32f0f403130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003fcf2fcc80f200cfc0f
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 12673917527
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f03c0ff03f000003c00f300c3c
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333033ccf23cc80f23fc8c3d3cf40313ff3ffc0cc4c32
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 12673917547
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3c33f0ffcf303fc00003c00fc00c3c
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f20ccc3f330c8f323cf40fd0ff40f2
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 12673917587
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf3cc8f3d30c80f200c4c3c3cf3f000003c00f300c3d
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 14081917227
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30c8c3df0f7c3230c7c0c00c7c0000030003033c31
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 14081917247
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f4c3203fc0310003c003033031
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 14465917267
noncomputable def c2545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f003303cc00c033000000c00f000f00
noncomputable def c2545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c31f0c403dfc300310c3330c3c33031
noncomputable def c2545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2545tll c2545tlr
noncomputable def c2545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0cb3323cf7f3df0f433dccf7032
noncomputable def c2545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc30ccc303cb0f2030fcc3
noncomputable def c2545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2545trl c2545trr
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2545t⟩
theorem c2545tll_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tll.values = true := by
  decide +kernel
theorem c2545tlr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tlr.values = true := by
  decide +kernel
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2545tll c2545tlr (by decide +kernel) c2545tll_closed c2545tlr_closed
theorem c2545trl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trl.values = true := by
  decide +kernel
theorem c2545trr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trr.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2545trl c2545trr (by decide +kernel) c2545trl_closed c2545trr_closed
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 14529917267
noncomputable def c2546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2546tll c2546tlr
noncomputable def c2546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fccc3f3c80c3c30fcc3
noncomputable def c2546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2546trl c2546trr
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2546t⟩
theorem c2546tll_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tll.values = true := by
  decide +kernel
theorem c2546tlr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tlr.values = true := by
  decide +kernel
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2546tll c2546tlr (by decide +kernel) c2546tll_closed c2546tlr_closed
theorem c2546trl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546trl.values = true := by
  decide +kernel
theorem c2546trr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546trr.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2546trl c2546trr (by decide +kernel) c2546trl_closed c2546trr_closed
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 14657917267
noncomputable def c2547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3303cc03030f000000c00f003f00
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb33d3cf4c3dc0c403dc0f433d
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2547tll c2547tlr
noncomputable def c2547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c003ccc8f32c3cb003
noncomputable def c2547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03fc30ccc300fc33f
noncomputable def c2547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2547trl c2547trr
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2547t⟩
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tll.values = true := by
  decide +kernel
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tlr.values = true := by
  decide +kernel
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547trl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547trl.values = true := by
  decide +kernel
theorem c2547trr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547trr.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2547trl c2547trr (by decide +kernel) c2547trl_closed c2547trr_closed
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 14593917287
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32c00c0310003c003030c3d
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 14913917287
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc32c0cc0ff00c70310003c003030c3d
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 15233917287
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0cccf2f3c80fff0f403130f4c0c0003c00f030c32
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 14081917327
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3d30c8c0c0003c000030031
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 14593917347
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c30cc00003c00fc03cc0
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf32030cc3230f433d3cf4332
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 15233917347
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f203ccc3230f433d3cf4f32
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 14085117367
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 14088317367
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 14101117367
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 14104317367
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 14120317367
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4c31f0c7c0c0003c003030031
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e30cbc3200fbc3e
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 14123517367
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200f80310003c003030c3d
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 14139517367
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80f200f80310003c003030c3d
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 14593917387
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0c3c03f000000c00f000cc0
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc80c300fcc3230f433d3cf4332
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 15233917387
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc00c7cc03030f0c3c03f000000c00f000cc0
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f300fc33f30c8f3230f433d3cf43f2
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 14081917427
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f4c3230f0000f000031
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 14081917447
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc32f0f4c3203fc031f0c4c3c0003c00f0f0c3d
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 14081917467
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cbc3203fc03130f4c3c0003c00f0f3c3d
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 14913917487
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3330cbc3203fc03130f4c3c0003c00f0f3c3d
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 15169917487
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc33f0fccff
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 14081917527
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c0003c000f03c3c
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf23fc8c3dfff00310cc4c32
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 14465917547
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf320f0c0fd30f4f3d30c8f3cff00c3cfc00000f000300f300031
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 14593917547
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc030f0f3c3303cc00003c00fc00fc0
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc80c30f0cc320cf4f3d03f4332
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 15105917547
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7cfc3ff3ffc30f3c3c0003c000f00cfc
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff20fcc0ff3ff4c3203f4cfd0ff4cf2
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 15233917547
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcc3203f43fd0fc8ffc00c4c3c0003c0033f0c3d
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 14085117567
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3203c80ce30f00310003c0000f0c3d
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 14101117567
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3380ff30c8c3d3cf4f323cf3cc030f03000003c00fc00031
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 14117117567
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 14120317567
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 14123517567
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f7c3c0003c0030f0031
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfe30fbc3e03fbcfe
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 14126717567
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 14133117567
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc30f3c3c0003c000f00cfc
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe0fc8ff230f4c3233c80fe
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 14139517567
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff80ff30c83f203f8ffc00c4c3c0003c0033f0c3d
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 14081917587
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f4c3230f0000f000031
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 15361917207
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c80ff00c4000f000c3d
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 16645117207
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3038c32f0cbc0e30f4c31f0c7c00000300000c7c3d
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 16648317207
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30c8c0e03ff0310003c0000c4c3d
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 17739517207
noncomputable def c2585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038c32003b00efff40320ff73fd3ff7032
noncomputable def c2585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2585tll c2585tlr
noncomputable def c2585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce03cf0f30f3b3cec338ccef338fce
noncomputable def c2585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c2585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2585trl c2585trr
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2585t⟩
theorem c2585tll_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tll.values = true := by
  decide +kernel
theorem c2585tlr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tlr.values = true := by
  decide +kernel
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2585tll c2585tlr (by decide +kernel) c2585tll_closed c2585tlr_closed
theorem c2585trl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trl.values = true := by
  decide +kernel
theorem c2585trr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trr.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2585trl c2585trr (by decide +kernel) c2585trl_closed c2585trr_closed
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 17867517207
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcec038c0e30c8032c0c800ec0f703100f7c000000c0000c4c3d
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3f33fcf0ff33cc0f3c3cf3ce33383ce3f383f3
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 16718717207
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec00c0ffc0c4c3d0003c0000c4c32
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 17038717207
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d0c00f000000c00f003f00
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc0c0c3c30cf0e30c8f32303b003
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 17102717207
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff03bc32303b003f0f7c3130f40310003c0030c4c32
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 17166717207
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec00cc3d0003c0000c4c32
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 17230717207
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff003300c03f30f4c320003c0000c4c0e
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 17742717207
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0ccc0ef0380fff0f7cf130f40310003c0033c4c32
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 17870717207
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03333cc0ff3038c3d30c80310003c00c0c4cce
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 16661117227
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 16661117247
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 16661117327
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 16661117347
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 16661117447
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4c3c0003c0000f3c3c
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc0ef0f4c32f0cbc0e
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 16661117467
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c0000f0c3d
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 16661117527
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0cfcf3f03c00003c00030003c
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33c8ff23038c3dfff00310cc4c32
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 16661117547
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230380310003c0000f00f1
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 16661117567
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3100f0c3c3cf3f000003c000c03cc0
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03380f23cf4c323cc8c0e
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 17048317207
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3c380c33cc8f3d30c8c0e00f7cc000c43000003c00fc00c3d
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 17176317207
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403100f4cc00003c00fc03cc0
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e030cf323cf4c320cc8c0e
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 17240317207
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc303030cf0e3cc8c0e000cf3d00f4c3df300000f003f0000c4c32
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 17051517207
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfc03cc000c43000000c00f000f00
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038f0e030cf323cf403230c800e
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 17243517207
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403100f4c3d3c03f000000c00f003cc0
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000c303030cc0e30c8f320038f0e
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 16670717207
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e00fcc3d0003c0000c4c32
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 16677117207
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8c3e00c4000f000c3d
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 16680317207
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ef0c8c3e03fcc3df0f40310003c00f0c4c32
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 16683517207
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03ffc3d30c80310003c0030f7c32
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 16750717207
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3ef0c8c3ef00fc3df0c4c3d00c4000c003c0030c4c32
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 17134717207
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00cc3d0003c0000c4c32
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 17198717207
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00cc3d0003c0000c4c32
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 17262717207
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3ff0cbc3d30c80310003c0030f4c3e
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 17390717207
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 17774717207
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfd30cbc3230f7c3d0003c0000c4cfd
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff33fbcfef0cccff
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 17838717207
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3333fbcfef0fcc3e30cbc3230f4000f000031f0f7c3e
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 17902717207
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 16693117227
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80cc0003c000030031
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 16693117287
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e00fc0310003c000330c3d
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 16693117327
noncomputable def c2622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ff3cc8f3d30c8c3e00c7cc003303000003c00fc00c3d
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  decide +kernel
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 16693117347
noncomputable def c2623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fcc3d30c8cf203300310003c00f030331
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2623t⟩
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  decide +kernel
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 16693117427
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80fc0003c0030f0031
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 16693117447
noncomputable def c2625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80310003c0003f0c3d
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2625t⟩
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  decide +kernel
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 16693117467
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80310003c0003f0c3d
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 16693117487
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4cfc0003c0003f3cfc
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0c8c3ef0fbc3f
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16693117527
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c000f000fc
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcff230f8c3200c433130f4cf2
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16693117547
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff80ff30c8c3e33f80310fc40fc0003c000ff0c3d
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16693117567
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c000f00cfc
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe0fc8ff230f4c3233c8c3e
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16952317207
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e0f0cc3d0003c0000c40fd
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 17080317207
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e0f0cf3203f4c3230f8c3dff00031fc00000f000300f300f3d
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 17272317207
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f7cc00003c00fc03fc0
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0cf3e30c8f3230f8003
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 17592317207
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83fd3ff4c3230f40fd0003c0000c4cfd
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffe33fbcfe3ff83f3
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 16699517227
noncomputable def c2635tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c0003c0000300cc
noncomputable def c2635tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f4031cf30fccff33031
noncomputable def c2635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2635tll c2635tlr
noncomputable def c2635trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8c3ecfc8ff2ffcbc3e
noncomputable def c2635trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffffe0ffb3fe3ff80ff
noncomputable def c2635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2635trl c2635trr
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tll_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tll.values = true := by
  decide +kernel
theorem c2635tlr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tlr.values = true := by
  decide +kernel
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2635tll c2635tlr (by decide +kernel) c2635tll_closed c2635tlr_closed
theorem c2635trl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635trl.values = true := by
  decide +kernel
theorem c2635trr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635trr.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2635trl c2635trr (by decide +kernel) c2635trl_closed c2635trr_closed
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 16699517287
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff230c8c3df0f43f200c4fccff30ccc0003c00f333031
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff33ffcff03ffffec0ff0ffcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 16699517327
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e03f83f230c8f3230f8c3d3330031f300000f003f000c30f3d
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 16699517367
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4ccc00c4c3df300c0c0003c00fc00f0c
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cf8f3e03f803e3cc80f20fc8c3e
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 16699517387
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcbcf20fcbc32f0f4c3233c80313f33fcc3330000f003c0cf330c3d
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcf3ff0fc33ffcffffe0ff8ffe33f8c3ef0f80fef3f8c3f
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 16699517427
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d30cbffc00c4c3d33f3cfc0003c00f0f0ffc
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80ff33fbcfe30fbc3e03f83fe
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 16699517447
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcbc3df3f7ffd3ff00310003c0033f0c3d
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe03fccfff3f83fef0f80fe33f8ffe
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 16699517467
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c3d30c8ffc0003c0033f0031
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefffbcfef0f80fe33f83fe
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 16699517487
noncomputable def c2643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230fbc3d30cbc323ff00310003c0033f0c3d
noncomputable def c2643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f03fccff0ff8ffe03f8cfef3fbffe
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2643t⟩
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tl.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tr.values = true := by
  decide +kernel
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 16699517527
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fc8c3e03f8cf20cc4c3d30c83f2
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 16699517567
noncomputable def c2645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff80ff0fc8c3e03f803130f4cfc0003c003ff0c32
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2645t⟩
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  decide +kernel
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 16699517587
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff33f8c3e03f83fe30c803130f4cfc0003c003ff03f2
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 16702717207
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8c3e00c4000f000c3d
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 17985917207
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cbc03f0ffc3df0c4c3d00c4000c003c0030c4c32
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 18165117207
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf7c03d0c0f4f0c00000330003c0000031
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f003fcf0c30c0cbc03e3c00c303f
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 18168317207
noncomputable def c2650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03ec0c8ffdfff4c320ff4cfdf3f40fd30f7c3dc3f73fd
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2650tll c2650tlr
noncomputable def c2650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3030fffef00f0c3cffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c2650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fffc3cf0cfc330ff0ff
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2650t⟩
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tll.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tlr.values = true := by
  decide +kernel
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trl.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trr.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 18305917247
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc32f00cc3f00c70310003c003030c3d
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 18305917267
noncomputable def c2652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03030c3303cc030333003c03c000000c000c03f00
noncomputable def c2652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf403dc0f4c3dc0c4c313c33f0c00c7c31
noncomputable def c2652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2652tll c2652tlr
noncomputable def c2652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ff03fcc80f2c3cbc32cccb0323cf7f3d30c8f32
noncomputable def c2652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3f03ff0ff30ffc3fc30ccc3f30cf3f
noncomputable def c2652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2652trl c2652trr
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2652t⟩
theorem c2652tll_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tll.values = true := by
  decide +kernel
theorem c2652tlr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tlr.values = true := by
  decide +kernel
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2652tll c2652tlr (by decide +kernel) c2652tll_closed c2652tlr_closed
theorem c2652trl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652trl.values = true := by
  decide +kernel
theorem c2652trr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652trr.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2652trl c2652trr (by decide +kernel) c2652trl_closed c2652trr_closed
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 18305917447
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cbc03f0ffc3df0c4c3df0f0000f000c3c00c4c32
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 18305917467
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc32f00fc3ff0f403130f4c3c0003c00f0f0c32
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 18305917547
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4c3c3cf0031fc03cc00003c000c03fc0
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ffc0fcc330c8f32f00c3c3
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 18369917207
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d0003c0000c4c32
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 18437117207
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f40310003000f000c31
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f303bc0ef00fc3f
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 18440317207
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0ef00cc3fc0c4c3d0003c0000c4c32
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 18456317207
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d30c803d30f433d3303cc00003c00fc00031
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc330fcf3ff00ff033cc8c0e3c380c3
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 18472317207
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0fbc03f0ffc32f0f4c32f0c4000f00003130f4c3e
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 18475517207
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3ff0cbc3d30c80310003c0030f4c3e
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 18625917207
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3d30c80310003c0030f7c33
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 18753917207
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d30c80310003c0030f7c32
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 18945917247
noncomputable def c2664tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc00f3033cc3cf3030cc00000f00003f00f0cc
noncomputable def c2664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fd0c0f400fd303f4c03d3ff30003103cc7c03d
noncomputable def c2664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2664tll c2664tlr
noncomputable def c2664trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330c0c833f20ffc8cffd30ff7c3fd03ff7cffd
noncomputable def c2664trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0ffccfff30c0fcf3f33c3cc03f30cfcc0ff3
noncomputable def c2664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2664trl c2664trr
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2664t⟩
theorem c2664tll_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tll.values = true := by
  decide +kernel
theorem c2664tlr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tlr.values = true := by
  decide +kernel
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2664tll c2664tlr (by decide +kernel) c2664tll_closed c2664tlr_closed
theorem c2664trl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664trl.values = true := by
  decide +kernel
theorem c2664trr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664trr.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2664trl c2664trr (by decide +kernel) c2664trl_closed c2664trr_closed
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 18945917447
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fff0f403130f4cfc0003c00f3f0c32
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 18945917547
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f433130f4cfdfff0cfcf3f03c00003c00f0f0031
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc330fcccf2fff4c323fcbc3f
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 19009917207
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f4c3d0003c0000c7c3d
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 19086717207
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fc03f30cfc33c0ff0ce30c80cec0c4000f00003130f4cce
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 19112317207
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff33fbc3d30c80310003c0030f7cfe
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 19115517207
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff3fbc33f0ffc3e30cbc3230f4000f000031f0f4cfe
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 19118717207
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff33fbc3d30c80310003c0030f7cfe
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 19134717207
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3233f8c3d0003c0000c7c3d
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 20481917227
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03103cc4fcccf3c30f0cc000c703c03cf00f00000003000000f03c00c
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ffccffccfc800fff03fc3032cc0c83f3d0c0f7303dcfcf433f2
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 20545917247
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ba40001225d248002b9d00000008a04ab70002954cadc000a5500005e222812adc2bc59200558057d445e56015f510055800010000000000402493800010000002bc44032b70af1648
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55805576b5e560155dac00000578972af22bc56cb2bc8af15b25ba4015e29dd248000382000a0001628abd0002add015778b32e5795de2ccb9caf4000ab740028af158a
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099821) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bc40010000), (unpackWindows 10 3 5 0x32bc95795ba595b8ab72f2b0156e9240028000), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099821) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 20609917247
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30c00ff0c0f430320cfc8003103cc403c000000f0003c333c03d
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 20737917247
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f4fccc000c40f313f30003c000000f0003c300f0cc
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff0cfc00ff0cfc8f0c3f0cf4333d0c0c8fcc3
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 20929917247
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f4003103cc4f0cc00000f00000f00fccc
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcfcc3003fc33f2f0cf4333d0c0c8f0c3
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 21057917247
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303df30f40f313f3300031f00f403c03c330fc0000000f0003cc000ccc
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f003fc0cc300c0cf0c33f30c33f20000c303200cf7c33d0f0c80c03
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 21249917247
noncomputable def c2679tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc000c4f3cc03f303fcc03f00f0cc00000f00000f0033cc
noncomputable def c2679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fd0cff7f0fd00ff4c3fd303f7c0fdf00f4303dfc0f4f0fd
noncomputable def c2679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2679tll c2679tlr
noncomputable def c2679trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff23c3cffffd0c0c833f2f3ff43ffdfcff40ffd33ff4fffd
noncomputable def c2679trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff3ffcc00ff3cfcc0ff30ffccf0ff
noncomputable def c2679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2679trl c2679trr
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2679t⟩
theorem c2679tll_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tll.values = true := by
  decide +kernel
theorem c2679tlr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tlr.values = true := by
  decide +kernel
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2679tll c2679tlr (by decide +kernel) c2679tll_closed c2679tlr_closed
theorem c2679trl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trl.values = true := by
  decide +kernel
theorem c2679trr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trr.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2679trl c2679trr (by decide +kernel) c2679trl_closed c2679trr_closed
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 21377917247
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f003fc33f20c0f430323c3cc003103cc403c000000f0003c333c03d
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 21505917247
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f4303d303f40f313ff300031f00f40fcc0cf30f3cc03f0000003c00003c03c3303fcc
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0ffccfff33cfccf0f30cfcc0ff30cfcbcffd0c0c80ffd30ff7c3fd33ff43ff2
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 21569917247
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7c0fd000c40f31f00f4f0cc3cf3003c000000f00003f00ffcc
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff03ffcf0f33cfccfff30c0c833f20cff7cffd0fff43ff2
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 21697917247
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff7c03d000c40f310c0f4f3cc03f3003c000000f0003c330ffcc
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff03fccfff3003fc3ff23c3cc303203ff7cffd0cfc8f3f3
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 20485117267
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf310c0f7c0313f330003103cc703c03cf00f00000003000000f00f0cc
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ffccfff3c3800fff03fc33f2ccfc830320fcf73f3dcc0cbc00e
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 20488317267
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da00001226d04800299d6aec29be900000000228100013788a040558053b3c5b56014ecf00558000100000000004020938000100000029bc400abb0a6fa40
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x537975da0014de9dabb000284e2ada29bd749ab68a6f5d2000a00016280028a6f58a015737d1b656d5cdf46d9b4120000e08abb000284e
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099309) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629bc0010000), (unpackWindows 10 3 5 0x1abb15765da0d5b4ab6adab015768240028000), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099309) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 20501117267
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00e003fc303d0c0c833f23c330003100000f00000f000f31
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 20520317267
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5f2a00012279548002b9d00000008a05ebe0a7b6605bd6014f9b00005e222817af82bc71500558057e442af82bc7150055800010000000000402a93800010000002bc4400abe0a7b660
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5f2a015e29d7cc0053dff2af8000ab797cc0057fc67af8000ab3800000578972ade29ed6c8002800058a000a2bc56296f5cf6c7f1e63e000a774055cf6c7f1e5520000e09eb78a7b5b2
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099821) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x53d805700a62bc40010000), (unpackWindows 11 3 5 0xf5f0abe2f985f2af5bcab7adeb0157caa40028000), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099821) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 20523517267
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d0fcf4003103cc4303d3cf00f0cc00000f00000f00fccc
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fc00fff03fc0cffccfcbc03e0c0cb30320cfcbcf3e
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 20533117267
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f0cc3f330fcc000000f0003c30003c0
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc33e003fc33f20c0f4333d0c0cbc03e
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2690M : Machine 4 := unpackMachine4 20481917287
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f0cc3f330fcc000000f0003c30003c0
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc33f003fc33f20c0f4333d0c0cbc03f
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 20481917327
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3003c00003c00fc03fc0
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3233c8ff230f4f3dff300310cc4c32
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 20481917347
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccff03c0cfc33cc00003c00fc003c0
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc8cf23fc8f3d00c433130f4c32
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 20485117367
noncomputable def c2693tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x673600006548000a900055d4400329000d5d4401736000025482e72900000308ce729000003180000000000100000a9000001000000000ab11000000e01ab1530
noncomputable def c2693tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x673900006aa500000156222810000500002aa50173900006aa5000b60005556800336000d556806729000069540000501ab16640001901ab16640000000002281
noncomputable def c2693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25464861108564) c2693tll c2693tlr
noncomputable def c2693trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x500abab26000003562c716000b900052b2600339000d2b260001901aaacd9000050000048a000b90004acd900339000cacd90000500aaacd90000500ab148a
noncomputable def c2693trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x339000d58e7000003562c7660000000055897000b9000d58e7000b9000554aa01739000024aa06739000064aa0001901ab14aa00339000d54aa
noncomputable def c2693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 107402210086) c2693trl c2693trr
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 895659193) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xd50005501ab100ab1000060000200000), (unpackWindows 7 4 5 0x67390173900339000b9000190000500000), c2693t⟩
theorem c2693tll_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tll.values = true := by
  decide +kernel
theorem c2693tlr_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tlr.values = true := by
  decide +kernel
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25464861108564) c2693tll c2693tlr (by decide +kernel) c2693tll_closed c2693tlr_closed
theorem c2693trl_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693trl.values = true := by
  decide +kernel
theorem c2693trr_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693trr.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 107402210086) c2693trl c2693trr (by decide +kernel) c2693trl_closed c2693trr_closed
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 895659193) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 20510717367
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33fc0f033f0c0303cc00003c00fc003c0
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcff23038f0e30c8f320cc4c3d3cf4cf2
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 20517117367
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff230f8f3e30c8f320cc4c3d3cf4cf2
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 20520317367
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x44d940002559456df09584d397cd9400025554d5c90000991d0000194c21405b3570000090900014000264b456cd0994dc5c15b7c256138d0014b0026624c00000265308000000000002005c91c00000800014b0000020015b44256138d0000000008501
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b7cd002561976cd5c00994c9db44d002561976df340095961856cd000097660056d584e7df80000002653170056d584e7d18000509989b2e0056d94dc44d8000500000b0a0056c00993624d5c9000007020001426532c29b44d0026654e
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95455808900465) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x95840099002542653000080000), (unpackWindows 10 3 6 0x15b7c015b6cd5c56d16df3456cd6d134d5c9000140000), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95455808900465) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 20523517367
noncomputable def c2697tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa69eed50b55800284c6d56001a133355800684cad560000c22b558000318000000004000548000100000029bc4000548053e3c
noncomputable def c2697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001228b5a80069ad6d6a001a6b735a80069ad00000008a040004de2281003269eed500d580d3e6c0656034f9b000280029a5
noncomputable def c2697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1772600148) c2697tll c2697tlr
noncomputable def c2697trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d6a001970800c9a7caae00013ddb2d8b5a80025c2036a0342ab819a80d0aae00013dd9a580028a7caa6016a0142ab80069a7caae
noncomputable def c2697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x66a034f75c0000053797016a034f75c0da80d3dd7016a014d7c80da80d35f2001a69ed76800c9a7b5da00013ddb39819a80d35f2
noncomputable def c2697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3528986748354) c2697trl c2697trr
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 682030218) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x69ec069805314de00180010000), (unpackWindows 10 3 5 0xc8335cd6adad4b5a81b5016a00340028000), c2697t⟩
theorem c2697tll_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tll.values = true := by
  decide +kernel
theorem c2697tlr_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tlr.values = true := by
  decide +kernel
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1772600148) c2697tll c2697tlr (by decide +kernel) c2697tll_closed c2697tlr_closed
theorem c2697trl_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697trl.values = true := by
  decide +kernel
theorem c2697trr_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697trr.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3528986748354) c2697trl c2697trr (by decide +kernel) c2697trl_closed c2697trr_closed
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 682030218) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 20539517367
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x313f33fcc3330f0cfc33ccc30303c0ff03f000003c00f303c0c
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f80ff0cf803e30f8f3e0fc80f233c8c3230f4f3d3cc8ff2
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 20542717367
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff230f8f3e30c8f320cc4c3d3cf4cf2
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 20673917387
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff33ccc3f300cc3c33f0c3330c0c0f03fc00300000f003f00f303c0c
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0cfcf3f00fcff20c0cc3f33c8f3203c8f3d0cc4c3d30c83f2
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 20993917387
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc7cccff33f0cff03c0c03303c03303cc03c000003003c00fc00fc0
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0c0ccf23fc80c30cc803230c833d00f4c3d3cf4f32
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 21313917387
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0cfc300ccf3003c00003c00fc03fc0
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fcff20cccc3f30c8f320cc4c3d3cf4cf2
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 21633917387
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fccfc33c0c3c300ccff03cc00f03f000003c000300c0c
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc03f3fc833330fcf3203c8f3d0cc4c3d30c8cf2
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 20481917427
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fc80ff33fcc320cc4c3df0f4cf2
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 20481917447
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7c31fff00310cc7cfc0ff03c00003c00f0f0ffc
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3233cbffdf3f4ffd30c8ff2
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 20485117467
noncomputable def c2706tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x8f200265725c800995c000d532c505242455341495eb955000113420055a00018219240002000000000800524000200bcf0000802968000608
noncomputable def c2706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x14009125c990024496172d99fd40000021404000d08501de346d9b209951b66c885cd7185f1fdd7ae3a47f7091a6d0b72d99fd4
noncomputable def c2706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49180074364) c2706tll c2706tlr
noncomputable def c2706trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x255002691b7a4009a4600544d24295bc000f1aa6f0003c68526d9b595005000242b7a401af69a6f0025cf495401af697f7b66d63726400090a
noncomputable def c2706trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x37a425ebbf71f9b5c77e3c8246d67972091b59c95425ebbf7219b57318000244d1771f46dde6b78c25f2ae265097cab80166d5327
noncomputable def c2706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 778918990) c2706trl c2706trr
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 93348468541) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x9b546db6609709144d002000), (unpackWindows 18 2 6 0x7f79728f2a6f56fde9265de372171f85c2dcc9925500b149005000), c2706t⟩
theorem c2706tll_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tll.values = true := by
  decide +kernel
theorem c2706tlr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tlr.values = true := by
  decide +kernel
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49180074364) c2706tll c2706tlr (by decide +kernel) c2706tll_closed c2706tlr_closed
theorem c2706trl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trl.values = true := by
  decide +kernel
theorem c2706trr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trr.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 778918990) c2706trl c2706trr (by decide +kernel) c2706trl_closed c2706trr_closed
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 93348468541) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 20501117467
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d00c43313ff3cfc0ff3ffc3cf3c3c0cf03c00003c0030f3f3c
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffff3bcce3f380fff038ff2ffc8cf230cbc32f3c8cce
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 20510717467
noncomputable def c2708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3fc0f0f3f3c0303cc00003c00fc003c0
noncomputable def c2708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbc3d3cf7f3d00c43310ff0ffcfff0c3d
noncomputable def c2708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2708tll c2708tlr
noncomputable def c2708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33bc0e3c3bf0e3fcbff2fcc8cf2f3c8c0e
noncomputable def c2708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccfff0fc33fff3803f30fcf3f
noncomputable def c2708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2708trl c2708trr
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708tll_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tll.values = true := by
  decide +kernel
theorem c2708tlr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tlr.values = true := by
  decide +kernel
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2708tll c2708tlr (by decide +kernel) c2708tll_closed c2708tlr_closed
theorem c2708trl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708trl.values = true := by
  decide +kernel
theorem c2708trr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708trr.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2708trl c2708trr (by decide +kernel) c2708trl_closed c2708trr_closed
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 20517117467
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310cc7cfc0ff03c00003c00f0f0ffc
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80fff0f8cfef0c8cf23fcbcfe
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 20520317467
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7cfd0cc4031f0c4c3d3ff3cfc0ff03c00003c00f0f3ffc
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffffe03ffcfff3fbc3e33f8cf230cbc323fc8ffe
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 20523517467
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310cc7cfc0ff03c00003c00f0f0ffc
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80fff0f8cfef0c8cf23fcbcfe
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 20533117467
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3ff3ffc00c4cfcf3f03c00003c00f0f03fc
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe03ffc3e33f8cf230cbc323fcbcfe
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 20539517467
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40313ff3ffc0cc4cfcf3f03c00003c00f0f03fc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffe03ffc3e33f83f2f0c8cf23fcbcfe
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 20542717467
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d30c8331fff003130f7cfc0ff03c00003c00f0f0ffc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffcfe3ffbc3e33c8ff233fbffe
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 20481917487
noncomputable def c2715t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f003fc303d0c0c833f23c3f0003100000f00000f000f31
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2715t⟩
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715t.values = true := by
  decide +kernel
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 20481917527
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf23fc8c3d00c433130c8ffcf3f03fcf0f0000f0003c033f3ffc
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 20481917547
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff203fcc3233f4ffd33c8331fff0031f0f0000f0003c0f3f0c3d
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 20485117567
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcc3f3cfccff303c0003c000f03c3c
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccce3f38cf20cc4c3d30c8ff2
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 20501117567
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033c30f3c3c3cf3cc00f003000003c00fc03fc0
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03fc0ce33c8ff23338c323cc8c3d00c43313cf40f2
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 20510717567
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3fc0f0f3f3c0303cc00003c00fc003c0
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fcff23338fce30c8f320cc4c3d3cf4cf2
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 20517117567
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33f8ffe33c8c3d30c8ff200c7cfcfff03c00003c00f0f0331
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 20520317567
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0cc7ffc00c4c3d0ff0cfcf3f03c00003c00f0f0ffc
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0ff8ffe33fc3f23fc8c323ff7ffd33c8cfe
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 20523517567
noncomputable def c2723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40313ff3ffc0cc4cfcf3f03c00003c00f0f03fc
noncomputable def c2723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffe03ffc3e33f83f2f0c8cf23fcbcfe
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  decide +kernel
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 20526717567
noncomputable def c2724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3ff3ffc00c4cfcf3f03c00003c00f0f03fc
noncomputable def c2724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3fc3fe3ff8ff233c83f233fbc3f
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2724t⟩
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  decide +kernel
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 20533117567
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 20539517567
noncomputable def c2726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f3f0ffcfff3c3c0003c000f00cfc
noncomputable def c2726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2726t⟩
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  decide +kernel
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 20542717567
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcff230c8cf233f8331fff0031f0f0000f0003c0f3f0c3d
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 20993917587
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0031f3f3c3cfcf03fc3f03cc00f03f000003c003303fc0
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c33fc80c303fc3323cc8f3d30f433d30c8cf2
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 21633917587
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fc8ff230f4c3233c83f3
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 21765117227
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f1ccfc4c031f00c403f130033c00c0000300003c0000031
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcf0cefc33800ff0c0cb3032fcfc4303dcc0f430ce
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 21765117247
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc733f1c0fc4c3f1f0fc40031c00c4c00c00000f000f003003f1
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0fffc33800ffc03fc30cecc33b303dfcfc4303d0c0c8f0ce
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 21765117367
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233380310003c00c0303f1
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 21765117467
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc433f1ccfc4f3f1f00f0003100000f000300f003f1
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffc33800ff303fc30cecc0f43032cc0c8f0ce
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 21765117547
noncomputable def c2734tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x5417665aca5a6579d905413665aca5a0939d9217176655c7da0939d91f6995e76485c002553298800060815000254f213400020000000008005240002007e2000182217136655c
noncomputable def c2734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xa61095a5c5f859969718695e785a61a539e16915f5e785a5f842569710056657d069840093350050957d04014008f250003cb1404002b2c5017e10024cd457d39e169
noncomputable def c2734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 34049) c2734tll c2734tlr
noncomputable def c2734trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x566b40b857c00a256a61000346801400090a7e1000346801423d02e7e15d95e95f853657a5a614d95e9457c01a1890054d9adf4015766b7d86900686269857657a5
noncomputable def c2734trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x15f657661e1a595d98715f093661c00023cb1700066b2c5e1a424d9877e16577279f8424dc9ea61093727857d765a9615f4d96a5a1a5365a968695d96a5a98595dc9e
noncomputable def c2734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144485425750) c2734trl c2734trr
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178335082865) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x66b5d94d965709308f002000), (unpackWindows 6 2 6 0x869a617e115f005000), c2734t⟩
theorem c2734tll_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tll.values = true := by
  decide +kernel
theorem c2734tlr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tlr.values = true := by
  decide +kernel
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 34049) c2734tll c2734tlr (by decide +kernel) c2734tll_closed c2734tlr_closed
theorem c2734trl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trl.values = true := by
  decide +kernel
theorem c2734trr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trr.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144485425750) c2734trl c2734trr (by decide +kernel) c2734trl_closed c2734trr_closed
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178335082865) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 21765117567
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce03fcc3d30c8cf2f0f00310003c00c0f03f1
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 21896317207
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc323338cc30fc703d0003c0000c4c3d
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 21960317207
noncomputable def c2737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403dc0c43f10003c0000c73f1
noncomputable def c2737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00ecff4ffd03f70fd0ff7ffd
noncomputable def c2737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2737tll c2737tlr
noncomputable def c2737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc30f0c0c3c30ccc3cf38fce333bcce0f3bfce
noncomputable def c2737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3f0ffc303ffcff
noncomputable def c2737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2737trl c2737trr
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2737t⟩
theorem c2737tll_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tll.values = true := by
  decide +kernel
theorem c2737tlr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tlr.values = true := by
  decide +kernel
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2737tll c2737tlr (by decide +kernel) c2737tll_closed c2737tlr_closed
theorem c2737trl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737trl.values = true := by
  decide +kernel
theorem c2737trr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737trr.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2737trl c2737trr (by decide +kernel) c2737trl_closed c2737trr_closed
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 22024317207
noncomputable def c2738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c2738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff70fdc0f4c3df0f43fd
noncomputable def c2738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2738tll c2738tlr
noncomputable def c2738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3f30c3c3cf0ffce333bcce3f38cc3
noncomputable def c2738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0fc0ffc3ffcff
noncomputable def c2738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2738trl c2738trr
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2738t⟩
theorem c2738tll_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tll.values = true := by
  decide +kernel
theorem c2738tlr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tlr.values = true := by
  decide +kernel
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2738tll c2738tlr (by decide +kernel) c2738tll_closed c2738tlr_closed
theorem c2738trl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trl.values = true := by
  decide +kernel
theorem c2738trr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trr.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2738trl c2738trr (by decide +kernel) c2738trl_closed c2738trr_closed
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 22280317207
noncomputable def c2739tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c400f1c03c7003100000f000000c4c031
noncomputable def c2739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c03d0c0f733f1c0fc4c3f10cfc4c03d
noncomputable def c2739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2739tll c2739tlr
noncomputable def c2739trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc38c30e0cc38030ecc0c8300ecc03b030e
noncomputable def c2739trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00ffc03ff30c3cc338f0ce0c30cf0c3
noncomputable def c2739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2739trl c2739trr
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c2739t⟩
theorem c2739tll_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tll.values = true := by
  decide +kernel
theorem c2739tlr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tlr.values = true := by
  decide +kernel
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2739tll c2739tlr (by decide +kernel) c2739tll_closed c2739tlr_closed
theorem c2739trl_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739trl.values = true := by
  decide +kernel
theorem c2739trr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739trr.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2739trl c2739trr (by decide +kernel) c2739trl_closed c2739trr_closed
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2741M : Machine 4 := unpackMachine4 22536317207
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f703d30f40310003c000fc7c3d
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcff303fccff3f38cf3fff4c3233383f3
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 22600317207
noncomputable def c2742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70310003c0000c43f1
noncomputable def c2742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bffd30cb3fdf0f70fd0ff4ffd
noncomputable def c2742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2742tll c2742tlr
noncomputable def c2742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcccf3f338fceff3bcf3
noncomputable def c2742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2742trl c2742trr
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2742t⟩
theorem c2742tll_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tll.values = true := by
  decide +kernel
theorem c2742tlr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tlr.values = true := by
  decide +kernel
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2742tll c2742tlr (by decide +kernel) c2742tll_closed c2742tlr_closed
theorem c2742trl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trl.values = true := by
  decide +kernel
theorem c2742trr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trr.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2742trl c2742trr (by decide +kernel) c2742trl_closed c2742trr_closed
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 22664317207
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70fd33f73fd0fc703d0003c0000c4c3d
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcff33338fce33cfc3f
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 22856317207
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f33fccfce30c8cce33cc3fd30f70fd0fc4000f000031c0f73fd
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 22984317207
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fcc0ff3f38c323338cf3c3f703d30f40310003c000fc73fd
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 21899517207
noncomputable def c2746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03bffd00c8c320ff73fdf0f40fdc3f4ffd
noncomputable def c2746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2746tll c2746tlr
noncomputable def c2746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ffce030f0c30f3b3cec338ccef338fce
noncomputable def c2746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcf0cfc3ff0ccff
noncomputable def c2746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2746trl c2746trr
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2746t⟩
theorem c2746tll_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tll.values = true := by
  decide +kernel
theorem c2746tlr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tlr.values = true := by
  decide +kernel
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2746tll c2746tlr (by decide +kernel) c2746tll_closed c2746tlr_closed
theorem c2746trl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trl.values = true := by
  decide +kernel
theorem c2746trr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trr.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2746trl c2746trr (by decide +kernel) c2746trl_closed c2746trr_closed
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 21963517207
noncomputable def c2747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2747tll c2747tlr
noncomputable def c2747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc30f0c0c3c30ccc3cf38fce333bcce0f3bfce
noncomputable def c2747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3f0ffc303ffcff
noncomputable def c2747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2747trl c2747trr
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2747t⟩
theorem c2747tll_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tll.values = true := by
  decide +kernel
theorem c2747tlr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tlr.values = true := by
  decide +kernel
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2747tll c2747tlr (by decide +kernel) c2747tll_closed c2747tlr_closed
theorem c2747trl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trl.values = true := by
  decide +kernel
theorem c2747trr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trr.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2747trl c2747trr (by decide +kernel) c2747trl_closed c2747trr_closed
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 22027517207
noncomputable def c2748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c2748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e3038c3200cb032003b3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c2748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2748tll c2748tlr
noncomputable def c2748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc30f0f0c3ff380c3330c3cecf38cce033b0cef338fce
noncomputable def c2748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fc03f3f0ffc3c0fccff
noncomputable def c2748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2748trl c2748trr
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2748t⟩
theorem c2748tll_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tll.values = true := by
  decide +kernel
theorem c2748tlr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tlr.values = true := by
  decide +kernel
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2748tll c2748tlr (by decide +kernel) c2748tll_closed c2748tlr_closed
theorem c2748trl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trl.values = true := by
  decide +kernel
theorem c2748trr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trr.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2748trl c2748trr (by decide +kernel) c2748trl_closed c2748trr_closed
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 22539517207
noncomputable def c2749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03bffd00c8c320ff73fdf0f4cfdf3f4ffd
noncomputable def c2749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2749tll c2749tlr
noncomputable def c2749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce03cf0f30f3b3cec338ccef338fce
noncomputable def c2749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c2749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2749trl c2749trr
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2749t⟩
theorem c2749tll_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tll.values = true := by
  decide +kernel
theorem c2749tlr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tlr.values = true := by
  decide +kernel
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2749tll c2749tlr (by decide +kernel) c2749tll_closed c2749tlr_closed
theorem c2749trl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749trl.values = true := by
  decide +kernel
theorem c2749trr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749trr.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2749trl c2749trr (by decide +kernel) c2749trl_closed c2749trr_closed
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 22603517207
noncomputable def c2750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038c32003b00efff40320ff73fd3ff7032
noncomputable def c2750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2750tll c2750tlr
noncomputable def c2750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce03cf0f30f3b3cec338ccef338fce
noncomputable def c2750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c2750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2750trl c2750trr
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750tll_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tll.values = true := by
  decide +kernel
theorem c2750tlr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tlr.values = true := by
  decide +kernel
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2750tll c2750tlr (by decide +kernel) c2750tll_closed c2750tlr_closed
theorem c2750trl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750trl.values = true := by
  decide +kernel
theorem c2750trr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750trr.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2750trl c2750trr (by decide +kernel) c2750trl_closed c2750trr_closed
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 22667517207
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00efff403230c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f303cf0f333cf3ce3f3bccec338cce0f3bfce
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3fcfff3f0fccff
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 22859517207
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2752tll c2752tlr
noncomputable def c2752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cf38fce333bcce0f3bfce
noncomputable def c2752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2752trl c2752trr
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752trl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trl.values = true := by
  decide +kernel
theorem c2752trr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trr.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2752trl c2752trr (by decide +kernel) c2752trl_closed c2752trr_closed
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 22987517207
noncomputable def c2753tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2753tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2753tll c2753tlr
noncomputable def c2753trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cf38fce333bcce0f3bfce
noncomputable def c2753trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2753trl c2753trr
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2753t⟩
theorem c2753tll_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tll.values = true := by
  decide +kernel
theorem c2753tlr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tlr.values = true := by
  decide +kernel
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2753tll c2753tlr (by decide +kernel) c2753tll_closed c2753tlr_closed
theorem c2753trl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753trl.values = true := by
  decide +kernel
theorem c2753trr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753trr.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2753trl c2753trr (by decide +kernel) c2753trl_closed c2753trr_closed
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 21838717207
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc7f3f13c3c7f0f100fc7c0310c3c4f000000030000000c730f1
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0fff000cc03ff00fff00e0c33b3032cc0f430323c03bf0ce
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 21902717207
noncomputable def c2755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c2755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff70fd30f7c3d03f43fd
noncomputable def c2755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2755tll c2755tlr
noncomputable def c2755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ffce333bcce3f3b003
noncomputable def c2755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2755trl c2755trr
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2755t⟩
theorem c2755tll_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tll.values = true := by
  decide +kernel
theorem c2755tlr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tlr.values = true := by
  decide +kernel
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2755tll c2755tlr (by decide +kernel) c2755tll_closed c2755tlr_closed
theorem c2755trl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755trl.values = true := by
  decide +kernel
theorem c2755trr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755trr.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2755trl c2755trr (by decide +kernel) c2755trl_closed c2755trr_closed
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 21966717207
noncomputable def c2756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c2756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e00c8c32c03b3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c2756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2756tll c2756tlr
noncomputable def c2756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c3000f003c30f3ce3f3bccec338cce0f3bfce
noncomputable def c2756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fffc3cf0cfc300ff0ff
noncomputable def c2756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2756trl c2756trr
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tll_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tll.values = true := by
  decide +kernel
theorem c2756tlr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tlr.values = true := by
  decide +kernel
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2756tll c2756tlr (by decide +kernel) c2756tll_closed c2756tlr_closed
theorem c2756trl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756trl.values = true := by
  decide +kernel
theorem c2756trr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756trr.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2756trl c2756trr (by decide +kernel) c2756trl_closed c2756trr_closed
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 22158717207
noncomputable def c2757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7cc0ff000310c00f000000c00f003f00
noncomputable def c2757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30cbf3d0ff4ffd30f7c3d3fc7ff100f4f3d
noncomputable def c2757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2757tll c2757tlr
noncomputable def c2757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c30f0f003cc0c0c3f338fcef03bf0e333bfce
noncomputable def c2757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0ff33f03ffcff
noncomputable def c2757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2757trl c2757trr
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2757t⟩
theorem c2757tll_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tll.values = true := by
  decide +kernel
theorem c2757tlr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tlr.values = true := by
  decide +kernel
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2757tll c2757tlr (by decide +kernel) c2757tll_closed c2757tlr_closed
theorem c2757trl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trl.values = true := by
  decide +kernel
theorem c2757trr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trr.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2757trl c2757trr (by decide +kernel) c2757trl_closed c2757trr_closed
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 22222717207
noncomputable def c2758tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1dae78dd5976b563756456678dd59005a616506b7400953d005093650456558dd590050023474000d2c5010009cb1405d3c000200000000080051c000200000002140597400953d
noncomputable def c2758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x65d0003c8ab74000f22add9e99eb6b755a67ad65d9e99eb401400070a76b00875e6b74296b6915900875e6b76986b690059e99d95976986b6965d0a5ada59755a67ad
noncomputable def c2758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 358246245) c2758tll c2758tlr
noncomputable def c2758trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xade000202c000234b1776b0027a5997699da8eadda676a3997800080b65d0956a385667a568676b9e95a185655a5686005a6740b8564009e4e76b5695a1ab74255a8e
noncomputable def c2758trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x656a678e9eb5a99e3a76560958e9c5427a619f75a9e9867eb582563a7150569867c56699e97776ba67a5dc5642569771500024cddd6800a55776b095a5ddd695a619f
noncomputable def c2758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 43633431) c2758trl c2758trr
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 337858606) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x9e9569a6709508d002000), (unpackWindows 6 2 6 0x76badd65d159005000), c2758t⟩
theorem c2758tll_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tll.values = true := by
  decide +kernel
theorem c2758tlr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tlr.values = true := by
  decide +kernel
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 358246245) c2758tll c2758tlr (by decide +kernel) c2758tll_closed c2758tlr_closed
theorem c2758trl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758trl.values = true := by
  decide +kernel
theorem c2758trr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758trr.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 43633431) c2758trl c2758trr (by decide +kernel) c2758trl_closed c2758trr_closed
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 337858606) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 22542717207
noncomputable def c2759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f1c0c4c310003c0000c4cf1
noncomputable def c2759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd30f7c3d33f43fd
noncomputable def c2759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2759tll c2759tlr
noncomputable def c2759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c0cc3f3cfccfcef038ccef33bfce
noncomputable def c2759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0fc0ffc3ffcff
noncomputable def c2759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2759trl c2759trr
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2759t⟩
theorem c2759tll_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tll.values = true := by
  decide +kernel
theorem c2759tlr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tlr.values = true := by
  decide +kernel
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2759tll c2759tlr (by decide +kernel) c2759tll_closed c2759tlr_closed
theorem c2759trl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759trl.values = true := by
  decide +kernel
theorem c2759trr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759trr.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2759trl c2759trr (by decide +kernel) c2759trl_closed c2759trr_closed
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 22606717207
noncomputable def c2760tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c2760tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bffd30cb3fd30f7c3d0ff4ffd
noncomputable def c2760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2760tll c2760tlr
noncomputable def c2760trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033f338fceff383f3
noncomputable def c2760trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2760trl c2760trr
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2760t⟩
theorem c2760tll_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tll.values = true := by
  decide +kernel
theorem c2760tlr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tlr.values = true := by
  decide +kernel
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2760tll c2760tlr (by decide +kernel) c2760tll_closed c2760tlr_closed
theorem c2760trl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760trl.values = true := by
  decide +kernel
theorem c2760trr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760trr.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2760trl c2760trr (by decide +kernel) c2760trl_closed c2760trr_closed
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 22798717207
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c8f00e0ccf403f10c0f43f3d0c3c4ffc0000c4f0c000000f0003cf003cf1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fcc33ff3fccc03f33cffc0f3f33cc3cce3fc3830cef00cfc3f3
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 21781117227
noncomputable def c2762tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16983e7862c82d2f9e18b2cb4be7862c02d2f9e18b16980a7862c85a029e18b12b4be7862c000029e1851698000030885a00000c212b48000100000000004000548000100b2d200004000003e78614
noncomputable def c2762tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x130b0a6f84c82d229be132cb48a6f84c02d229be13130b000284cb42c000a1312b48a6f84c02d2000a1316984df3b3c85a137cecf16980053b3c4c2cf9e18b2d0b3e7862c85a0014ecf20b4800284c
noncomputable def c2762tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295725524524) c2762tlll c2762tllr
noncomputable def c2762tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2281b41937ce9821664df3a605a5937ce982d060053a60001937ce9813064df3a600018014e98130b3e6f84cb42cf9be1320b4be6f84c02d2f9be1312b4be6f84cb2d2f9be1313060053a60
noncomputable def c2762tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb416f9be696165be6f9a55a56f9be6961658a6f9a50016f9be695305be6f9a54c1629be6940058a6f9a55a5629be69569580029a50000f9bca0400280029a58596000a696d058a6f9a5
noncomputable def c2762tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10941057) c2762tlrl c2762tlrr
noncomputable def c2762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095340185676) c2762tll c2762tlr
noncomputable def c2762trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cb480065c14ad200197060b480065c1b42cf9d16c61683e745b14c2cf9d16c40b480065c1b2d2f9d16c52b4be745b182d2f9d16c40003e745b15a6029d16c61680a745b102d2f9d16c56983e745b1
noncomputable def c2762trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28053c3e5a56000126a165800049a85a0f9bd7661680a6f5d95a60f9bd764002800048ab42cf9bd706cb4be6f5c14c2cf9bd7052b4be6f5c1b42c00197040b4be6f5c182d2f9bd7056980a6f5d9
noncomputable def c2762trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308622874049) c2762trll c2762trlr
noncomputable def c2762trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x53797b41737cd34a165cdf34d25a5737cd34ad0580534d2001737cd349305cdf34d20016014d34ad05cdf3c3e859737cf0f9695cdf3c3eb416014f0f8002cdf3c3e4c1737cf0f930580534d2
noncomputable def c2762trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c2d37cdebed0b4df37af5a6137cdebe0b4cdf37afb2d337cdebe1684df37af02d337cdebed0b00537af000137cdebecb480537af4ad2014debe0b480537af4c2c014debd2b4cdf37af
noncomputable def c2762trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48452941743) c2762trrl c2762trrr
noncomputable def c2762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307146796094) c2762trl c2762trr
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10962353) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f980537cde29bc0010000), (unpackWindows 15 3 5 0x1685930b42d05a610b2ed05a60b5a56002ecb4c1694ad205a40028000), c2762t⟩
theorem c2762tlll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlll.values = true := by
  decide +kernel
theorem c2762tllr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tllr.values = true := by
  decide +kernel
theorem c2762tll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295725524524) c2762tlll c2762tllr (by decide +kernel) c2762tlll_closed c2762tllr_closed
theorem c2762tlrl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlrl.values = true := by
  decide +kernel
theorem c2762tlrr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlrr.values = true := by
  decide +kernel
theorem c2762tlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10941057) c2762tlrl c2762tlrr (by decide +kernel) c2762tlrl_closed c2762tlrr_closed
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095340185676) c2762tll c2762tlr (by decide +kernel) c2762tll_closed c2762tlr_closed
theorem c2762trll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trll.values = true := by
  decide +kernel
theorem c2762trlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trlr.values = true := by
  decide +kernel
theorem c2762trl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308622874049) c2762trll c2762trlr (by decide +kernel) c2762trll_closed c2762trlr_closed
theorem c2762trrl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trrl.values = true := by
  decide +kernel
theorem c2762trrr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trrr.values = true := by
  decide +kernel
theorem c2762trr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48452941743) c2762trrl c2762trrr (by decide +kernel) c2762trrl_closed c2762trrr_closed
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307146796094) c2762trl c2762trr (by decide +kernel) c2762trl_closed c2762trr_closed
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10962353) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 21781117247
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380ff30f4c32303803103c400c0003c000c303f1
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 21781117327
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce03fcc3230f4f3d3cc830c00c7f000003c00f3003f1
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 21781117347
noncomputable def c2765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce03fcc3230f4f3d3cc830c00c7f000003c00f3003f1
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2765t⟩
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  decide +kernel
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 21781117447
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xadf9d8ad7002424ab74adf858ad71facda1f54009858ad70026762b5c7eb95a7d5000256891426b95a7d5231c000200000000080051c00020000035024509acda1f54
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x98655da6b7e19576926b96755849acd855617eb3615585fae59d56126b0028d26b8c008d1d00908d750400253c5010000021404000d2c5010050023475fac00a349
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186766371700) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x59e568fab542368867dd00248d801423502e25d00248d8016195a3e0050001c2802659e5adadf96796b4024d865adadf9e55da6b7c235da1adf36196b6b8c00070a
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x26b08d863dfac23618f26b9e59dfc9ae19677f7eb8659dfdfae79677f0008653c9eb56795a9e00008d2c5df5e59d8967d7361625895e59d896ad58656a78002794f27
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 40212387990) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 645486441) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x9679e586536108d002000), (unpackWindows 7 2 6 0x7eb26bae3adf009005000), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186766371700) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 40212387990) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 645486441) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 21781117467
noncomputable def c2767tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36a000a332a9a8a6b8ccaa6ab9d93100daae764c4aa6a000a3300002e76694aa6a29d9312b138000100000000004000538000100000029d9a500da8a764c4
noncomputable def c2767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b548a6b9d5001a29ae755358800299d6d62000a6753548a6b9d50000b9aca040000a6f281aa6ab9ae3300daae6b8cc00000008a04002800299d
noncomputable def c2767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58664073420) c2767tll c2767tlr
noncomputable def c2767trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b58cd73b2e000a014ecf9b588053b2e000b35cecb9358cd73b2e4d620000e29b58800038a6d52b9ae754006ae6b9d5000a0000e293588053b2e
noncomputable def c2767trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9a80535c7036a014d71ea9acd735a7036b35cd69c0004d735b76d5335ceb68006cd73ada6d52014eb680068053ada4d5335ceb680000053797
noncomputable def c2767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328353196762) c2767trl c2767trr
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328401529301) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980535cd629ac0010000), (unpackWindows 9 3 5 0x1b5aa6adac5358800d6d529aa40028000), c2767t⟩
theorem c2767tll_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tll.values = true := by
  decide +kernel
theorem c2767tlr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tlr.values = true := by
  decide +kernel
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58664073420) c2767tll c2767tlr (by decide +kernel) c2767tll_closed c2767tlr_closed
theorem c2767trl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trl.values = true := by
  decide +kernel
theorem c2767trr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trr.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328353196762) c2767trl c2767trr (by decide +kernel) c2767trl_closed c2767trr_closed
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328401529301) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 21781117527
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c33f3cc00f03f000003c000303fc0
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03fcff23cc8cf23338c3d3cf4331fff00310fc4c32
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 21781117547
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c433c00c7cc00003c00fc0003c
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e3338f3230f4f3d30c8c0e
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 21781117567
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf3f000003c000c03cc0
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce3338f3230f4f3d30c80f2
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 21976317207
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccce030c00e30c8f320c3833d0fc4c3df300000f003f0000c4f3d
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 22168317207
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c330c833d3cf4f320fc7cc000c43000003c00fc00c3d
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 22296317207
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccce030c3323cf4c323cc8c3d00c43f13300000f003f00f30033d
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 22171517207
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fc03cc000c43000000c00f000f00
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c38cce030cc3230f4f3d00c8f32
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 21790717207
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc7cc00003c00fc00031
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfcf0e30c8f323038cce
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 21797117227
noncomputable def c2776tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ddd16ce8d1d474db3a34751d16ce8d0b770051a345ddc01468d0b7745b3a345ddc0000c21d4700003082ddc0000c228b48000100000000004000548000100bad20000401d470051a34
noncomputable def c2776tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28ea366d74cbba8d9b5d328bb8a2d74c016e28b5d31cbb8a2d74cbaee28b5d31cbb8002744a3a828b5d32eea00027445ddd36ce8d28ea0002744016e0009d12eea0a2d74c
noncomputable def c2776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787939539508) c2776tlll c2776tllr
noncomputable def c2776tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16e00196e5cbb80065b9a3a800196e4b7580028a55dd6000a296eea00065b9000a000a2940000a2d2810000d9b4a06ebbb66d74c72eed9b5d328bbb66d74c00000008a05d4580028a5
noncomputable def c2776tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb77366d5d15ddcd9b57457770a2d5d1751c28b5744b770a2d5d1751cd9b5745cbbb66d5b9a2eed9b56e6eea366d5b9baee00196e68ea366d5b9016ed9b56e6ebbb66d5b9
noncomputable def c2776tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2799110743481) c2776tlrl c2776tlrr
noncomputable def c2776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24618915660) c2776tll c2776tlr
noncomputable def c2776trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x75160001268b75800049a5dd6d9b6775d45b66d9dd2dd6d9b6774002800048aa396d9b67757758a2d9dd000ad9b6775d458a2d9dda39628b6776ee58a2d9dd2dd628b6776ee5b66d9dd
noncomputable def c2776trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ee5cdb3bb6751736ceed8002cdb3bb62dd716ceed9775c5b3bb6a39736ceeda8e5c5b3bb6bb9716ceedaee58051bb6000a0146eda8e58051bb6000b16ceed9d45c5b3bb6
noncomputable def c2776trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089132186) c2776trll c2776trlr
noncomputable def c2776trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ddd16cdabe8ea45b36af751d16cdabe8bb80516afbaee0145abcb7745b36af016e0145abe8ea00516afbba80145abc00045b36975dd736ceed80000051697000136cda5dcbb80516af
noncomputable def c2776trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28bbcdb36afbaef36cdabc05bcdb36afa3a936cdabeeea4db36af72ef36cdabdd474db36af2ddd36cdabe8bbc5b36af016f16cdabdcbbc5b36afbaef16cdabd7774db36af
noncomputable def c2776trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223982913199) c2776trrl c2776trrr
noncomputable def c2776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787536886710) c2776trl c2776trr
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 681761245) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136ce2d980516cda28b40010000), (unpackWindows 16 3 5 0xbaef45ddcbb80b7bba9475177716ee751cbbacb75ba8bbb97472c0028000), c2776t⟩
theorem c2776tlll_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlll.values = true := by
  decide +kernel
theorem c2776tllr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tllr.values = true := by
  decide +kernel
theorem c2776tll_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787939539508) c2776tlll c2776tllr (by decide +kernel) c2776tlll_closed c2776tllr_closed
theorem c2776tlrl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlrl.values = true := by
  decide +kernel
theorem c2776tlrr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlrr.values = true := by
  decide +kernel
theorem c2776tlr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2799110743481) c2776tlrl c2776tlrr (by decide +kernel) c2776tlrl_closed c2776tlrr_closed
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24618915660) c2776tll c2776tlr (by decide +kernel) c2776tll_closed c2776tlr_closed
theorem c2776trll_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trll.values = true := by
  decide +kernel
theorem c2776trlr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trlr.values = true := by
  decide +kernel
theorem c2776trl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089132186) c2776trll c2776trlr (by decide +kernel) c2776trll_closed c2776trlr_closed
theorem c2776trrl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trrl.values = true := by
  decide +kernel
theorem c2776trrr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trrr.values = true := by
  decide +kernel
theorem c2776trr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223982913199) c2776trrl c2776trrr (by decide +kernel) c2776trrl_closed c2776trrr_closed
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787536886710) c2776trl c2776trr (by decide +kernel) c2776trl_closed c2776trr_closed
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 681761245) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 21797117247
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc7c03100fc7f00c00000f0003c0300031
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fff0fe003ff30320c0f7303d0c0c830fe
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 21797117327
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe03fc3f130f4c323033c0c0003c000030031
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 21797117347
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c00f0303f1
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 21797117367
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3230f8cfe00c43f10003c00f030c3d
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 21797117467
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a066d989e96c4016698a5b126d9a6296c401660009af26d980026bc0000000040005380001009b4e000040005989e96c4
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cda98a6335b3689e98cd000a98a6334b36a6298cd6cda0009e7400289e98cd000098aca04002800279d2cda0009e74b3689e98cd
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10400385) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf4c66b8b36c5319a66cdb14c6698002804f9ae6cda013e698b36bd319a62cda0000e29b36800038a2cda013e699b36bd319a6
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d9c5314b70166f4c52de6d9bd314b7016714c52dc059804f4b70000013d65c0003d31597000114c565e6d9804f4b7
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743643566) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089546) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x114c5e98804f4c5227a40010000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10400385) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743643566) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089546) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 21797117527
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fc8cfe3ff8c320cc43f130f4cf2
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 21797117547
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff30c8cfd3ff4cfe0fc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 21797117567
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c00f0f03f1
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 21928317207
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d03f43f10003c0000c4c3d
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcffefff4c3233f83c3
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 21992317207
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd0fc4c3d0003c0000c7c3d
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0ff8ffe30c80fe33f83c3
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 22056317207
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff7c3df3f43f10003c0000c4c3d
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c330c8cfe3ff80ff
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 22184317207
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf40310fc4c3dfc03cc00003c000c03fc0
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe0f0c0ff30c8f32f3f43fdfff4cfe
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 22312317207
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d00c43f1f0f7cc03f03f000003c003303fc0
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c33ff80c303fc3323ccbffdf3f43fd30c8cfe
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 22376317207
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf7cfd30f7c3d3cf7fc000c7f000003c00f3003f1
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3030f0c0ff33f8ffefff4c323cc8003
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 22568317207
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f43f10003c0000c4c3d
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffefff4c3233f83f3
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 22632317207
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 22696317207
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 22888317207
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 23016317207
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 21803517207
noncomputable def c2796tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa26c5f34002800269d2cd60009a75735800269d00000008a0400009a92810000000040005380001009ace000040000045e9281
noncomputable def c2796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf8be699735800038a000a0136698002b62f9a65cd717c5f34002800038a5cd626c5f34002c5f17cd2cd717c5f34b35800038a
noncomputable def c2796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770285705165) c2796tll c2796tlr
noncomputable def c2796trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd6f8be719735804d9c62cd6d8be719735b62f9c6016717c56fa6b9c5f15be9ae600096d805989b15be9ae626c56f8b35804d9c6
noncomputable def c2796trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9be2f8af0166d8be2be6b9b62f8af0166f8be2bc059804d8af0000013525c000362f4970000f8bd25e6b9804d8af
noncomputable def c2796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594974468550) c2796trl c2796trr
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24024982966) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c44d8be2f6c5e01340010000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c2796t⟩
theorem c2796tll_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tll.values = true := by
  decide +kernel
theorem c2796tlr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tlr.values = true := by
  decide +kernel
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770285705165) c2796tll c2796tlr (by decide +kernel) c2796tll_closed c2796tlr_closed
theorem c2796trl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796trl.values = true := by
  decide +kernel
theorem c2796trr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796trr.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594974468550) c2796trl c2796trr (by decide +kernel) c2796trl_closed c2796trr_closed
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24024982966) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 21806717207
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccfe3ff80ff3ff4c3d33f40310003c000fc4c32
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 21813117227
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe03fc3f130f4c3203303cc0003c000030031
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 21813117267
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3100fc4fccc00f3000313f30003c000000f0003c300f0cc
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc30fe033f83cfef00fbc33e0ccf430320cfc800fe
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 21813117287
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c000f303f1
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 21813117327
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccfe3ff8c3230f4f3d3cc8031ff003ccfc00000f000300f3003f1
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 21813117347
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc00c7f0cf3303ccf303fc00003c00fc03c0c
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff233f8ffe30c8f320fc4c3d3cf4cf2
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 21813117447
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe3ff4c323ff83f130f43fc0003c0000c4cfd
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 21813117467
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c000ff03f1
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 21813117527
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fc8cfe3ff8c320cc43f130f4cf2
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 21813117547
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3233f8ffe00c43f10003c000ff0c3d
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 21813117567
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe33c83f20fc4c3d30c8ff2
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 22200317207
noncomputable def c2808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7fc000c7f000003c000c03cc0
noncomputable def c2808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffe0f0cf323cf43fd30c8cfe
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2808t⟩
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  decide +kernel
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 21819517227
noncomputable def c2809tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033300cc30333000c00000f0000003000cc
noncomputable def c2809tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30f3ccfcf3033ccc0f30c3ccf0f3333cc
noncomputable def c2809tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c2809tlll c2809tllr
noncomputable def c2809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc733f13cfc7c3f1c0fc4c3f10cfc70031fff300031cff30cfccf3f303fcc3ff3003f1
noncomputable def c2809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c2809tll c2809tlr
noncomputable def c2809trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcbcff20ffcb0ff2cc0f4303203fc8cff2
noncomputable def c2809trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ff8f0fefffc830fecc3fbf0fe
noncomputable def c2809trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2809trll c2809trlr
noncomputable def c2809trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ff00ff303fffffecfff8fffe003ffcffec3ff8cffefcff833feccff8f3fe03ff83ffe
noncomputable def c2809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c2809trl c2809trr
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2809t⟩
theorem c2809tlll_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tlll.values = true := by
  decide +kernel
theorem c2809tllr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tllr.values = true := by
  decide +kernel
theorem c2809tll_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c2809tlll c2809tllr (by decide +kernel) c2809tlll_closed c2809tllr_closed
theorem c2809tlr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tlr.values = true := by
  decide +kernel
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c2809tll c2809tlr (by decide +kernel) c2809tll_closed c2809tlr_closed
theorem c2809trll_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trll.values = true := by
  decide +kernel
theorem c2809trlr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trlr.values = true := by
  decide +kernel
theorem c2809trl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2809trll c2809trlr (by decide +kernel) c2809trll_closed c2809trlr_closed
theorem c2809trr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trr.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c2809trl c2809trr (by decide +kernel) c2809trl_closed c2809trr_closed
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 21819517287
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f13fc4c3d3f300310003c003330cf1
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03f03ff0ff0ff8ffef0f8cfef3fbffe
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 21819517327
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310c30ccc3f33cc00003c00fc03fc0
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff8f3230f4f3d30c83f2
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 21819517367
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310fc4f0c3330fccf303fc00003c00fc00c0c
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fc33e33f83fe03c83f23cf4c323cc803e
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 21819517387
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4fcc00c40f1f303fc00003c00fc00ccc
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fccfe0ff8ffe30f8f3e30c8f320fc80fe
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 21819517427
noncomputable def c2814tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdd7af6bead3b5ebdafab4dd7a86bead3b5ea1afab43ef6f6bead375e8008ab4ed7a0022ad37ba8000408000000004000558000100af6a0001080fbda1afab4
noncomputable def c2814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf6e4a040028002bad01f6015f7f0000000228100002bcca040038affdc43ef6000ab72bdab5edebcaf6a0437af37bab5edebc000ef6ff71007db5eddfc
noncomputable def c2814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3829635538620) c2814tll c2814tlr
noncomputable def c2814trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdfc4e080005ff1382ed7af6bdb54003a1af6ed000ef6bdbb7b5ea1af6d53ef6f6bdb54fbda1af6d5dd7a0021b57b5e80086d5dd7a86bdb5775ebdaf6d5
noncomputable def c2814trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdeead7b5fdebdab5ed7f701f6d7b5fbf7ba810d7f7af6a0435fdc00000579970000d7b727c0028057fce0000f6fe2580000aff896000ad7b7f9807d810d7ef
noncomputable def c2814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c2814trl c2814trr
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081660704469) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x57fbdbf00aef6bd0d7b5ed021a00200010000), (unpackWindows 9 3 5 0x76bddd7a7dec07dd7b5deea001c0028000), c2814t⟩
theorem c2814tll_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tll.values = true := by
  decide +kernel
theorem c2814tlr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tlr.values = true := by
  decide +kernel
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3829635538620) c2814tll c2814tlr (by decide +kernel) c2814tll_closed c2814tlr_closed
theorem c2814trl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trl.values = true := by
  decide +kernel
theorem c2814trr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trr.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c2814trl c2814trr (by decide +kernel) c2814trl_closed c2814trr_closed
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081660704469) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 21819517467
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffefffbcfef0f8cfe0ff8c320fc4c3d3ff0000f000cfc00c43f2
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 21819517487
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4c3d33f4ffc0003c0033f0031
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcffe0fc8cfe0ffbc3f
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 21819517527
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe33c83f20fc4c3d30c8ff2
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 21819517567
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe03fccfe30c83f20ff80310fc4cfc0003c003ff0c3d
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2819M : Machine 4 := unpackMachine4 21819517587
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0ff83f233f8ffe30f40310fc4cfc0003c003ff0c32
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 21822717207
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0fc4c3d0003c0000c4c32
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 23041917227
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c4f0ccfc330003130033c00c0000300003c00030cc
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcf3f2fcfc800ff00fc833f2cc0f43032cc0cb33f2
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 23105917247
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320c0f7303d300f40031c00c7c03d3c33030cccc330c00c00000f000f0033f0cc
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffc30f30c33c30c00fffcfcb33f23cfcbc3f2c0fc8c3f20cfc830c3
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 23169917247
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc8cc300c703d0003c003330c3d
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 23297917247
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb30320c0f4c03df00f7303d000c430ccfc330f00c00000f000fc033c031
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc0ff300fcf0c3fc30fc03f0c30cf3f2fcfcbf0f2cc3c8f0f200fcb30c3
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 23745917247
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d0c0f40031f00c4c03dfc03030cc00000f0003c033f0cc
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff03ff30f33c3cff0f33cfcbf3f20c0cb303200fc830f3
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 24065917247
noncomputable def c2826tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc00f3033cc3cf3030cc00000f00003f00f0cc
noncomputable def c2826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fd0c0f400fd303f4c03d3ff30003103cc7c03d
noncomputable def c2826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2826tll c2826tlr
noncomputable def c2826trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20c0c803f20cfc8cffd30ff7c3fd03ff7cffd
noncomputable def c2826trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3ff33ffccf3f33c3cc03f30cfcc0ff3
noncomputable def c2826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2826trl c2826trr
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2826t⟩
theorem c2826tll_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tll.values = true := by
  decide +kernel
theorem c2826tlr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tlr.values = true := by
  decide +kernel
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2826tll c2826tlr (by decide +kernel) c2826tll_closed c2826tlr_closed
theorem c2826trl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trl.values = true := by
  decide +kernel
theorem c2826trr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trr.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2826trl c2826trr (by decide +kernel) c2826trl_closed c2826trr_closed
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 24257917247
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fcc0ff0fcb3fd30c8cf330f4031c0f4ccc0003c003f330fd
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 23045117267
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c0c4c3df0f4cccf3300cc0003c00c330031
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffff380ffc3fc3cecf3800e3fcbff2c038fce
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 23048317267
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2c00c4303dcc0f4f0ccfc33030cc00000f000cc3300031
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0fff003800ffc03fcf3f2fcfc833f230fcbc3f2ccfc8c00e
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 23067517267
noncomputable def c2830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f2c0380310003c003330c3d
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  decide +kernel
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 23080317267
noncomputable def c2831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7fcc00c7ccc0003c003330fcc
noncomputable def c2831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffd30cbcfd30f7c3d33f4ffd
noncomputable def c2831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2831tll c2831tlr
noncomputable def c2831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecffb03ecfc8ff2ffcb0fe
noncomputable def c2831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2831trl c2831trr
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2831t⟩
theorem c2831tll_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tll.values = true := by
  decide +kernel
theorem c2831tlr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tlr.values = true := by
  decide +kernel
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2831tll c2831tlr (by decide +kernel) c2831tll_closed c2831tlr_closed
theorem c2831trl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831trl.values = true := by
  decide +kernel
theorem c2831trr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831trr.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2831trl c2831trr (by decide +kernel) c2831trl_closed c2831trr_closed
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 23083517267
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbc32f0f4c320fc8031c0c4ccc0003c00f330c3d
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff80ffc3fc3fecff8cfec0fbc3ef3f8ffe
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 23096317267
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4ff130f4cfd3f300310003c003330cf1
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffbffe03ff0fe0fcb03ef0fbcfe
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 23105917287
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f43032000c7c0310c0f7f00c0c330f0000000300003c033f0cc
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0fff000cc03ff00fc03f23cfc8f0f20c3cb30f2fc3cbf3f2
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 2) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 2) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 2) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 23169917287
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30320c3c8303d000c70031cc0f430cccc330f00c00000f000fc033f0cc
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ffc03ff000cc03f003ffc3f23cfc803f23c3cbf0f2c0fcbf3f2
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 23297917287
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cb30f2cc0f700310c0f43032fc33030cccc330f00c00000f000fc0300031
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03ffc0fff00ffc003300fc00ff0000cf3f2fcfcb03f2fc3c803f2f0fcb0003
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 23425917287
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff0c3c803f2f000c00310c0f4f00c00000f0000c3303032
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 23745917287
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f430cc000c4f00c0000330003c003f00c
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f3300ffc0330c0c830f200fc8f0f3
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 23873917287
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c800310c0f7303dfc03030cc00000f0003c033f0cc
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff03ffc033300ffc03f00fc8f3f2cc3c8f0f2fc3cbf3f2
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 23937917287
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cb30f20c0f7303d0c0c830ccfc330f00c00000f000fc0300031
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0fffc0ccc03ff00ffc033cc0ccf3f2fc3c803f2fcfc8f033
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 24065917287
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf43f3d000c430cc0f330303d3cc30ffc03c030f0c000000f0003cf00ff0c
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fcc33ff3fccc03f33cffc0f3f33cc03f20c3c83cf2f00cfc3f3
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 24193917287
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff00ccc03ffc3c830f23c3c803f20c0f430cc000c4f00c00000f000fc0303032
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 23041917327
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f203fcc3230f4f3d3cc830c3333f000003c00f300031
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 23105917347
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f2030cc320cf4f3d3cc80310c30cccf300000f003f000030c3d
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 23169917347
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc80c330c833d3cf4f3200f4ccc00c7f000003c00f300c3d
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 23297917347
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ccc00c403df300c0c0003c00fc00f0c
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030c03f0cfc0f23cf4c323cc83f2
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 23425917347
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc80c330c833d3cf4f3200c7cc033303000003c00fc00c3d
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 23489917347
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fc30ccc00c7cc00003c00fc03c0c
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f2030cf320cf4f3d30c8cf2
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 23553917347
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f2030c3323cf4c323cc8c3d33300313300000f003f00f30033d
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 23617917347
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc303030c3f230c8f32000c33d00c4c3df300000f003f003330f3d
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 23745917347
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f203ccc3230f433d3cf4f32
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 23809917347
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff3cc8f3d30c83f230f4ccc00c7f000003c00f30033d
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 24065917347
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f33fccfc30cccf3303c0ff03f000003c00f303c0c
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fccf20fc8ff23cf4c320cc4c3d0cf4f32
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 24193917347
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff3cc8f3d30c83f230f4ccc00c7f000003c00f30033d
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 24257917347
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f33cc00003c00fc03fc0
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f30fccf320cf4f3d30c83f2
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 23048317367
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc0c40f1c3c7ccc0003c003330031
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcc38f0e03fcc0e0fcb3f23fc830e
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 23061117367
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03fcf323cf4c320fc8ccc00c7f000003c00f300c3d
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 23064317367
noncomputable def c2858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03fcf323cf4c320fc8ccc00c7f000003c00f300c3d
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  decide +kernel
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 23080317367
noncomputable def c2859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f4c3df0f7cfd33c4031f0c4ccc0003c003f30ff1
noncomputable def c2859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3ffbcfe0ffbc3ef0c83f20cfbffe
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2859t⟩
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tl.values = true := by
  decide +kernel
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tr.values = true := by
  decide +kernel
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 23083517367
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fcbc3d30cbc3233300310003c00f030c3d
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe03fccfff3f83fef0f833e33f8ffe
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 23099517367
noncomputable def c2861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e0cf80f23cf4c323cc83f2
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  decide +kernel
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 23041917387
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0f23cf4c323cc83f2
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 23045117427
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df3f0031c0c40fcc3f0c3c0003c00f0f0cfc
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffff380ffc3fc3cecf38ff20fcb3f2ffc8fce
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 23054717427
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcfce3fcbff20f3bfce
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 23061117427
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40c313fcf030fc0f3f0f3c0fcf03f00000000f00003c00f03c
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc03ce003fc30ff0c0c83f323c0f43f3d3fcf403f2
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 23077117427
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffe0fc83fefffbc3d00c4c3d33f0000f003c3cf3f0c32
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 23080317427
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd00c4c3df0f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefff83f2fff4c320ff80ff
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 23083517427
noncomputable def c2868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f7c3d30c8cfc0003c00f0f0031
noncomputable def c2868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fef0f8cfef3f8ffe
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2868t⟩
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  decide +kernel
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 23086717427
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3ff83f20ffbffef0f403130f7c3c0003c0033f0c32
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 23093117427
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80ff0fc8ff2f0f4c3233c83fe
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 23099517427
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe30c83f20ffbffe
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 23045117447
noncomputable def c2872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff30c83f20f3803130f40fc0003c0033f3c3d
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2872t⟩
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  decide +kernel
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 23054717447
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc320fc83ce00c4c3d0003c0033f3c3d
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 23061117447
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cfc3ff0031fc03cc00003c000c03fc0
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ce03fccff30c8f32fcf7cfdfff43f2
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 23077117447
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc320fc83fe00c4c3d0003c0033f3c3d
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 23080317447
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f4ffc0003c0033f0031
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3fefff4c320fc80ff
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 23083517447
noncomputable def c2877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2877t⟩
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tl.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tr.values = true := by
  decide +kernel
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 23086717447
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc320fc83fe00c4c3d0003c0033f3c3d
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 23093117447
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7c3d33f433100c7c3130f4ffcf3f03fcf0f0000f0003c033f3ffc
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe03ffcff0ff83f23fcbc32fff4c3233c8ffe
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 23099517447
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03fccff0fcbffd30c83fef0f403130f4cfc0003c003ff3cfd
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 23045117467
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4c32f0c703130c4c3df3f30fc33f3c00000300003f0031
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03fcfceff3b0ff0f38c0ef038ff20fcb3f2ffcb3ce
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 23048317467
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0310c0f7f0fc00000f0000c3f00031
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fff00e003fff3f2cc0c803f23cfc8f00e
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 23061117467
noncomputable def c2883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff00c3cf0f3f000003c000c03cc0
noncomputable def c2883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c4c3df0f4ffcfcf0cfcf3f3ffc
noncomputable def c2883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2883tll c2883tlr
noncomputable def c2883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fcbf3230cbc323cc8cf2
noncomputable def c2883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcfcefc3bcce0f3bfce
noncomputable def c2883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2883trl c2883trr
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2883t⟩
theorem c2883tll_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tll.values = true := by
  decide +kernel
theorem c2883tlr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tlr.values = true := by
  decide +kernel
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2883tll c2883tlr (by decide +kernel) c2883tll_closed c2883tlr_closed
theorem c2883trl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883trl.values = true := by
  decide +kernel
theorem c2883trr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883trr.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2883trl c2883trr (by decide +kernel) c2883trl_closed c2883trr_closed
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 23064317467
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f2f0380310003c0033f0c3d
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 23077117467
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffef0f83fefff8c3230f7c3df3f0000f000cfc00c43f2
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 23080317467
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd30cbcfdf0f4cfd3ff4031f0c4cfc0003c003ff0c3d
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefffbcfe0fcbc3e0ff80ff
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 23083517467
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 23093117467
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f2f0f80310003c0033f0c3d
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 23096317467
noncomputable def c2889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffff80fff0f8c320fcbcfe33f403130f4cfc0003c003ff0ffd
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2889t⟩
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  decide +kernel
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 23099517467
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3ffbffef3fbc3e33f83fe30c803130f4cfc0003c003ff03f2
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 23080317487
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfd3ff00310003c0033f0c3d
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbc3f0fc8cfe0ff80ff
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 23083517487
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 23086717487
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f233fbc3f00c4c3d0003c0033f0c32
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 23093117487
noncomputable def c2894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc00ff033fc3cff030fc00000f00003f00f0fc
noncomputable def c2894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe00fc833f20ffc8303d3fff0003103cc43032
noncomputable def c2894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2894tll c2894tlr
noncomputable def c2894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fff8f03ffc0fc0ffe00ff833fe3cff83ffe
noncomputable def c2894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c2894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c2894trl c2894trr
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2894t⟩
theorem c2894tll_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tll.values = true := by
  decide +kernel
theorem c2894tlr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tlr.values = true := by
  decide +kernel
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2894tll c2894tlr (by decide +kernel) c2894tll_closed c2894tlr_closed
theorem c2894trl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trl.values = true := by
  decide +kernel
theorem c2894trr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trr.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c2894trl c2894trr (by decide +kernel) c2894trl_closed c2894trr_closed
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 23099517487
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff03ffcff3ff8cfe0ffbc3f30c803130f4cfc0003c003ff03f2
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 23102717487
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccfe3ff80ff30c803130f4cfc0003c003ff03f2
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 23041917527
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f23fc8c3200c433130f4cf2
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 23169917547
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff0ff4c320fc803130f4cfc0003c003ff00fd
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 23297917547
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30c83f20f0c03130f4cfc0003c003ff03fd
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 23425917547
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3fc033f3f000003c000c03cc0
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f20f0cc3230f4f3d0ff4f32
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 23489917547
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00c433133f3cfc0003c00f0f0ffc
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc83c303fccf20ff4ffd30c83f2
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 23553917547
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc033f0ffc3303cc00003c00fc00fc0
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f2030c3c330c83320cf4f3d0ff4f32
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 23617917547
noncomputable def c2903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f0ffc00c7cc00003c00fc03fc0
noncomputable def c2903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c3f20ff4c323cc8003
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  decide +kernel
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 23745917547
noncomputable def c2904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  decide +kernel
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 23809917547
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8ffd30c83f333f403130f4cfc0003c003ff03fd
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 24065917547
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff0031f0f0cfc0003c000f03cfc
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff20fcc0ff30c8cf233f43fd3ff43f2
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 24193917547
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 24257917547
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 23045117567
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc83ce33f00310003c0003f0c3d
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 23054717567
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f20f380310003c0033f0c3d
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 23061117567
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20f38c3230f4f3d3cc8ffcff00cfcfc00000f000300f300031
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 23077117567
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f20ff80310003c0033f0c3d
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 23080317567
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f23ff4c320ff803130f4cfc0003c003ff0cfd
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 23083517567
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 23086717567
noncomputable def c2915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f20ff80ff00c4c3d0003c0033f0c32
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2915t⟩
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  decide +kernel
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 23093117567
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 23099517567
noncomputable def c2917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc83fe3ff00310003c0033f0c3d
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  decide +kernel
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 23041917587
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc320fc80ff3ff00310003c0033f0c3d
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 24385917247
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fcc3d30c80c303300310003c00003003d
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 24385917447
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c0310003c0003f0c3d
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 24520317207
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc00e03380c300f4c3d0003c0000c4c32
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 24523517207
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fc0ce30c800e030c03d30f7c000000c0000c4032
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 24526717207
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0c03f000c00e03380c300c803d30f7c000000c0000c4c32
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 24533117207
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcf323cf4c32033bcc000c43000003c00fc00c3d
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 24552317207
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3d0003c0000c4c32
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 24555517207
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33fbc3230fbc3e30f7c3d0003c0000c4c32
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0c0ff0ff8ffefff8cff
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 24558717207
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fcc3d0003c0000c4c32
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 24705917207
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3230f4f3d3ccbcc0ff003000003c00fc00031
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 24769917247
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f40f31f00f4fccc00000f0003c3300031
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc03c3003fcf0c30ccf430320cfc8fcc3
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 24769917447
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3df3f7c310cc4c3df3f3ffc0003c00f0f0031
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3fc83c330cbc3233c80ff
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 24833917207
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fc0ff00cc00003c00fc03cc0
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0c3320cf4f3d30c8f32
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 25025917247
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f73fd30f7031c0f7c3dff33ccc3f33c0c0003c003330031
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 25025917447
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcfffd30c80fff0f403130f4cfc0003c003ff3cfd
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 25160317207
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf338fcef03b3fd30c8ccef0f703d30f40310003c00c0c70fd
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 25163517207
noncomputable def c2935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d30f7c3d00c70310000c00f00003d
noncomputable def c2935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce3338c0e30c800ec03bc0e
noncomputable def c2935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2935tll c2935tlr
noncomputable def c2935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f333cfcf30fcc0f3cf38fceff3b0f3
noncomputable def c2935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcc0ffc3ffcff
noncomputable def c2935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2935trl c2935trr
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2935t⟩
theorem c2935tll_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tll.values = true := by
  decide +kernel
theorem c2935tlr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tlr.values = true := by
  decide +kernel
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2935tll c2935tlr (by decide +kernel) c2935tll_closed c2935tlr_closed
theorem c2935trl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trl.values = true := by
  decide +kernel
theorem c2935trr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trr.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2935trl c2935trr (by decide +kernel) c2935trl_closed c2935trr_closed
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 25166717207
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cccf33f38ccef33bfce30c8c3df0f40310003c00c0c7c0e
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fcff30fcf3f3ffcf0ff
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 25192317207
noncomputable def c2937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcccfe3ff80fffff7c3df3f40310003c0030f4c32
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2937t⟩
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  decide +kernel
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 25195517207
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30cbc32f0f8c3d0003c0000c7c3d
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbffe0fcccff
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 25198717207
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff3ff8c3233f80310003c0030f43f3
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 25345917247
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff4c0fdf03f7c03d000c40f310c0f43fcc3cf300fcc3c33000003c0000fc00cf30ffcc
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0ffccfff33cfcc03f30cfcc0ff30ffc830320cfc8cffdf0ff40ffdf3ff4f0f3
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 25345917447
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7cfdf0c433130f7cfcfff03c00003c00f0f0031
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3fc83f330cbc3233c80ff
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 25345917547
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7c3c0003c000f03cfc
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccf233f4ffd30c8ff2
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 25416317207
noncomputable def c2943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f33fccfce30c8cce33cc3fd30f70fd0fc4000f000031c0f73fd
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  decide +kernel
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 25419517207
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cf38fce333bcce0f3bfce
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 25448317207
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f333f8ffe03ffffdf0f7cfd0fc4000f00003130f4c32
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 25451517207
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c32f0cbc3e0fc4c3d0003c0000c7c3d
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbffe0fcccff
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 25473917227
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd71e000b2d40000002281000a000b2d4fae0002b643c74016795231d0059e548eb8000ad923188b35d4c01e22cd7530f188b35d4cd72c00014200000000100015a00004038f68000100000e2cd749007d0059e54
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231d0b359f301f42cd67ccf1d0b359f33eb80166afc0000b3548300000166a5e3ae0059abf3c639ace3a8003e6b38ea01e39ace3a8002800068a8eb80029f6400066a9382d71e0001aaa318e6b38ea
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1077499963353) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb22cd40010000), (unpackWindows 12 3 5 0x8eb87d7231d1e3a01f518c4f1880f1d71e001c0028000), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1077499963353) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 25473917327
noncomputable def c2948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20fccc3230f4f3d3cc8fcc0c30cccf300000f003f00ff00031
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  decide +kernel
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 25473917347
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f33cc00003c00fc03fc0
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f30fccf320cf4f3d30c83f2
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 25473917387
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f33cc00003c00fc03fc0
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f30cfc3f23cf4c323cc80f3
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 25473917427
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30c83f20fcccff
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 25473917447
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f330c83f203ffcfd30f7c3d3ff0000f000cfc00c7ffd
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 25473917487
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f230f4c323ff0000f000cfc00c43f3
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 25473917527
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcff20fcccf20cc4c3d30c83f2
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 25473917547
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 25473917587
noncomputable def c2956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc320fc83f33ff00310003c0033f0c3d
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2956t⟩
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  decide +kernel
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
