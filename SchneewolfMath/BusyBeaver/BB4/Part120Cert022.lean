import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2133M : Machine 4 := unpackMachine4 16429441557
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f0040c1c3040fc00c00f0c3c30fc
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f803330cc03e3f07fc1c0080fe
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 16429921557
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330ff00200f80fef0040c100c00fc30043c1
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 16430721557
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c304c0100c00fcc3f3c01
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e3f07fc1c0c80fe
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 16430881557
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c00fcc3f00c1
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ec0c8c32f0c80fe
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 16431041557
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cc03eff0703203fb3c1c3043c1f00403003f30fc0304fc1
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 16431521557
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c304cc1f307c0100c00fcc3f00c1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03e3f07fc1c0cb03e
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 17708961557
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c304cc1f3070fc00c303003f00c1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03e3f07fc1f00b03e
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 17709121557
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00fcc3f3001
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff04002f0080fe
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 17709281557
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c00fcc3f30c1
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e000b002f0080fe
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 17710241557
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc3c100c00fc0307c02
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 17710721557
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c00fcc3f3c01
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff07032f0c80fe
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 17710881557
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc3c100c00fc0307c32
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 17711681557
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe30cfc3200f80c100c00fc0f040fe
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 1069129577
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c20f0803e030400d00c003c03f00cd
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 1069137577
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0020f0803e030400d00c00fc00040cd
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 1069145577
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330f0803e030403003f00cd
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 1069169577
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330f340c103340fc00c03300ff03c2
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 1069177577
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3300080c20f080c1003400100c00fc0c040cd
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 1069185577
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3c200f80cd00c00fc0304302
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 1069217577
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c130f400100c00fcc3f3c01
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffc200fb3c2000b0020f08fc2
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 3629281577
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb3c23f080fe00080c1c3070fc00c00fcc0043c2
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 16429281577
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0c1000bc0100c00fcc3f00c1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ecf08fc2ff080fe
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 4909441577
noncomputable def c2155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c33030403003f03c2
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2155t⟩
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  decide +kernel
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 17709441577
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83c200fbcfc00c00fc33f00c1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc330ff8ffefffbc33
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 1069761577
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0c10f080fc00c03300ff003e
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 2350241577
noncomputable def c2158tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x98900f17b02270001e29309c00078a4012403c5ec30950000a9c0000000060309500001800001161c60000200078a4
noncomputable def c2158tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2612000f0a400000032010000c38c80538900157e8c62403c5ec089b00f17b026240055fa318900157e8
noncomputable def c2158tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342446704560) c2158tlll c2158tllr
noncomputable def c2158tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c02afc49263078bf12538c1e2fc49c63078bf12489c1e2fc49c612000f0a40021e2fc49013078bf12709c1e2fc49
noncomputable def c2158tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9161d238002000048ec270000123b18c02afc49c2700abf12498c02afc494e300abf1240449e2fc59
noncomputable def c2158tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591634562121) c2158tlrl c2158tlrr
noncomputable def c2158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1341237771305) c2158tll c2158tlr
noncomputable def c2158trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x98c00154be263003c52f938c00f14bec63003c52f804c00f14be261200574a93848015d2ac61200574a889c00f14be
noncomputable def c2158trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x78b0e0c04480003834e120000e0d38480f1662c63000552f804480f1662261203c598b18480f1662
noncomputable def c2158trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1343251109054) c2158trll c2158trlr
noncomputable def c2158trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1300aea49d38c1e2c927c63078b249f09c1e2c927000878b249c04c1e2c927227078b249c98c1e2c927
noncomputable def c2158trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc612000155d3848007547c612001d51f18c02ba927c2700aea49c98c02ba9274e300aea49c9848007547
noncomputable def c2158trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591634606375) c2158trrl c2158trrr
noncomputable def c2158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18419469087) c2158trl c2158trr
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988690) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa80f13c59161c0038000), (unpackWindows 12 3 5 0xc6309c6098c613822700263184a709261202240020000), c2158t⟩
theorem c2158tlll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlll.values = true := by
  decide +kernel
theorem c2158tllr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tllr.values = true := by
  decide +kernel
theorem c2158tll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342446704560) c2158tlll c2158tllr (by decide +kernel) c2158tlll_closed c2158tllr_closed
theorem c2158tlrl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlrl.values = true := by
  decide +kernel
theorem c2158tlrr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlrr.values = true := by
  decide +kernel
theorem c2158tlr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591634562121) c2158tlrl c2158tlrr (by decide +kernel) c2158tlrl_closed c2158tlrr_closed
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1341237771305) c2158tll c2158tlr (by decide +kernel) c2158tll_closed c2158tlr_closed
theorem c2158trll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trll.values = true := by
  decide +kernel
theorem c2158trlr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trlr.values = true := by
  decide +kernel
theorem c2158trl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1343251109054) c2158trll c2158trlr (by decide +kernel) c2158trll_closed c2158trlr_closed
theorem c2158trrl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trrl.values = true := by
  decide +kernel
theorem c2158trrr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trrr.values = true := by
  decide +kernel
theorem c2158trr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591634606375) c2158trrl c2158trrr (by decide +kernel) c2158trrl_closed c2158trrr_closed
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18419469087) c2158trl c2158trr (by decide +kernel) c2158trl_closed c2158trr_closed
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988690) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 4910241577
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0803c1300080cfc000c00cf0003f000c1
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c3f330c03c3033000f800fe033f80f33
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 17710241577
noncomputable def c2160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c00f003f03fc
noncomputable def c2160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f833efcfbfc2fc0bcc20f0803e
noncomputable def c2160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2160tll c2160tlr
noncomputable def c2160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330ff8ffefff8333
noncomputable def c2160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2160trl c2160trr
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tll_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tll.values = true := by
  decide +kernel
theorem c2160tlr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tlr.values = true := by
  decide +kernel
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2160tll c2160tlr (by decide +kernel) c2160tll_closed c2160tlr_closed
theorem c2160trl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160trl.values = true := by
  decide +kernel
theorem c2160trr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160trr.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2160trl c2160trr (by decide +kernel) c2160trl_closed c2160trr_closed
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 18990241577
noncomputable def c2161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c2161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff833e0f043c200f80fe
noncomputable def c2161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2161tll c2161tlr
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fccfc330cccf3333ccc3f
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161tll_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tll.values = true := by
  decide +kernel
theorem c2161tlr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tlr.values = true := by
  decide +kernel
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2161tll c2161tlr (by decide +kernel) c2161tll_closed c2161tlr_closed
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 4910561577
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0c10fcb3f233f3cfc00c00fcc3f00c1
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c33333f3fe00fb03e0ff8ffe
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 17710561577
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff83fe3ff8c3300f80c10fc8cfc00c00fcf3f3c3e
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 1070729577
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370c13307cc103f30fc00c3030c0f00c1
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfff200fb03e0fcb3f2f334cf2f3c8ff2
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 1070737577
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03070c1c03400100c00fcc3f0c01
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfff200fb3f200cb0320fc8ff2
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 1070745577
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ef3370c133370fc00c00fc03043f2
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 1070777577
noncomputable def c2167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32d6739012acb59ce6b2a8000d250000965880400032d6711012a00264c4e438000201ac8e00008049590009cf4000000006000020009cac756400273d00000003201
noncomputable def c2167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x255c965ad55d572596b55abaa0d59d240022596b55001c965ad56aea812cb45012a0d59d2404a812cb45abaacb59ce4000012cb4503aa04b2d140ea8356749
noncomputable def c2167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63001421625) c2167tll c2167tlr
noncomputable def c2167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x80001638000013989221c80000e0a472000038275640000e08958800966575620025996aea812c9597564006ad540ea812c95900220025996aea8000969
noncomputable def c2167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116000120eb2e8000483755c965ab68957001aada755c006ab68002012cada001c965ab680ea81398ca75640026ac804a81398caabaa04e63289572596ada
noncomputable def c2167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 642366049958) c2167trl c2167trr
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 642366155605) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1a4b2c04b00048000), (unpackWindows 14 3 5 0x2aea81d5012aeac89593aae255c003ab239c8791c843900020000), c2167t⟩
theorem c2167tll_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tll.values = true := by
  decide +kernel
theorem c2167tlr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tlr.values = true := by
  decide +kernel
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63001421625) c2167tll c2167tlr (by decide +kernel) c2167tll_closed c2167tlr_closed
theorem c2167trl_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167trl.values = true := by
  decide +kernel
theorem c2167trr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167trr.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 642366049958) c2167trl c2167trr (by decide +kernel) c2167trl_closed c2167trr_closed
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 642366155605) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 1070817577
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c1c304c0100c00fcc3f3c01
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfff200fb3f2f3f70320fc8ff2
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 3630881577
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c30403230cb00100c00fcc3f00c1
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe30cc03ecfc8ff2ffc8cfe
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 12590881577
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cccfe00cc00f00f83c10fc80fc00c00f003040fe
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 16430881577
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c30703230cbc0100c00fcc3f00c1
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30cc03ecfc8ff2ffc8cfe
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 25390881577
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff803e03f8cfe03043c100c03f003f03f2
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cc3f330fccff
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 2351361577
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04c3fc03ff0cffc003f0c0fc000c00ff0300f003fc
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ffe0c0cc30cf0ffc8003e00fc833f203fc803fe
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 17711361577
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c83f200fbcfc03040fc00c03f033f03c1
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc330ff8ffefff8c3f
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 18991361577
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83c10fc803e33f3cfc00c03f003f00c1
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ffbffe30cfc3f
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 17711521577
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03e03f0403f2000fbf0fc000c000fc3c3f000c1
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0cc30ff3c3fff3fe00ff833fe3cff83033
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 18991521577
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff83f200f80fef3f00c100c00fc33f03c1
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffff8c33f0cfc3f
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 2351841577
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f200fc800c103ff0cffc03f04c0fc00ff0c03c000c00ff0003f0c3fc
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c3fcf0c33c03cf0cf3c0ffe0c0cc003e03fc83ff200ff80ff3
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 4911841577
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x136780f1caa949e03c72aad2780f1caa93d40002a7800245a748e000003c5a4acf50000a9e0000d38c806cf500078d40000000c80400200078a40000000060000045a718093d4001e350002000048e
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb49e001d51d3678007547226c78e64fed291e3993f4da478e64fe5278007547011278b6c7deaa8000383000078b4e0d36900f17e694a403c5f9ad2900f17e601120000e0e5291e3993f
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591364298678) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5b169c0038000), (unpackWindows 12 3 5 0x226c9b4ad294a524d9f693e527d9ea93d402240020000), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591364298678) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 17711841577
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c83f200fbcfc03040fc00c03f033f03c1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffc330fcfffe0ff8ffe30ccc3f
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 18991841577
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0ff83c10fc803e33f3cfc00c03f003f00c1
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fccc3ffff8c33f0cfc3f
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 2348801597
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04c3fc03ff0cffc003f0c0fc000c00ff0300f003fc
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff30ffcc30cf0c3cc03f300ff80ffe0c0cc33f3
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 3628809597
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fc00ff3003c0ffc33ff0003f00ff0c3fc033f0000c30030ccfc0cff0
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30034c0cd33f043fc1cff04c0c103f0400c103ff30ffcc03070fc1
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c2183tll c2183tlr
noncomputable def c2183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff8303330ff80ffec3ffb003e00ff8cfcd03f370fcd000fb03fe
noncomputable def c2183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcc33c33cfccf3f0ff333fccc3f300fcf03f303fcc30cf
noncomputable def c2183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c2183trl c2183trr
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183trl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trl.values = true := by
  decide +kernel
theorem c2183trr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trr.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c2183trl c2183trr (by decide +kernel) c2183trl_closed c2183trr_closed
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 3628825597
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94a517e649489b0007545012517e649400045a3201000917e649492945f9925949278bf3600449e2fcd8249278bf36000200078a4000000006000001e2d1804d94001e3500000003201
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x249203c6cfe52480f1b3f926c03c5eac00000f1693226c03c5eac04480f1b3701120000e0c9291e2f4e694a478bd3993650000a9e000800012380021e2d48e012478bd39acaa8000383
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2515508688197) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5e78b40038000), (unpackWindows 11 3 5 0x124d889b4a5224a402493654a49249202240020000), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2515508688197) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 3628849597
noncomputable def c2185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc03ff00ff0003f00cfc00cc03330000c030300f0c03f30
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400cd303340ccd33034c30d033040fc130034cf0d
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2185tll c2185tlr
noncomputable def c2185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc0ffe0c0cc3c3300cf80f3e33f34003e030f803fe
noncomputable def c2185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30cf0f33c33cf0cfcc0ff30c3cc3cf300fcc3ff3
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2185t⟩
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tll.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlr.values = true := by
  decide +kernel
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trl.values = true := by
  decide +kernel
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trr.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 3628873597
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd30f34cf0d33034c30d3033400c103f0400fc000c00ff0033f0c00d
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf0fccc03f30f33c30330f0cc03fe000f80c3e03ff83333
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 3628889597
noncomputable def c2187tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc0c3f330fc003f0303ccc0f300fc0ffc30ff033fc33030000c0303003fc33ff0
noncomputable def c2187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd003f700fdc00f73fc1000f4c03d33f040fc1c3f0400c10fff33ffcc03043fc1
noncomputable def c2187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c2187tll c2187tlr
noncomputable def c2187trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f30c0cc03f3c3ff8c3fe03ff8cffe00ff8cffd000f80ffdc0ff4c3fdc3ff703fe
noncomputable def c2187trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcf33f3c3fcf03f3c33cfccf3f0fcfc0f3f30cf00f3cc0cf0033f00cf0c33cc3cf
noncomputable def c2187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2187trl c2187trr
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c2187t⟩
theorem c2187tll_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tll.values = true := by
  decide +kernel
theorem c2187tlr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlr.values = true := by
  decide +kernel
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c2187tll c2187tlr (by decide +kernel) c2187tll_closed c2187tlr_closed
theorem c2187trl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trl.values = true := by
  decide +kernel
theorem c2187trr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trr.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2187trl c2187trr (by decide +kernel) c2187trl_closed c2187trr_closed
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 3628905597
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89a00075c50008000123a8e700075c50001168c805ce700075c54d1c001d7168e580078cc4d16001e33000200078a4000000006000001e2d1807396001e3300000003201
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226803c5cbc04480f1a37739c03c5cbe8e700f172f4d1c03c5cbdcb98000383a2e60000e0d345800099e7396000267a8e5800099e01120000e0c00000f1693
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568513678) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 10 3 5 0x89a268ea39ce739345d1cb739602240020000), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568513678) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 3628929597
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff400c103f04c03d03fc03ff0000c030f00cfc000fc
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c03f30c33c33cf00ff80ffe03ff4cffd000f83033
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 3628953597
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd33ff40fc1300f4c0fd00ff00ffc000c00ff0003f000c1
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff30ffcc30cf0c3cc03f300ff80ffe0c0cc33f3
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 4909121597
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21880000c0800000032010001178c804c43000020100000000600000262f180000800262b1b230000201
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11604c64fc00001317935c9a000249c8b900096c693640000c08002000058e000898bd6380458000483
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2500207837954) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 10 3 5 0x24d911725c9a022db231886918843100020000), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2500207837954) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 4909281597
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11604c64fc00001317935c9a000249c8b900096c600080001638002262f58e0116000120db230000302318c0000c0a46300003020000000c8040000000180000098bc60000200098ac0001178c8064d90000302
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 9 3 5 0x49b222e4b934045b646918c63180020000), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 4909441597
noncomputable def c2193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3040ffc33ff000fc000c0c0f003fc0c0fc
noncomputable def c2193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff8c0fe00ff8003eccf040fc130008c03e
noncomputable def c2193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c2193tll c2193tlr
noncomputable def c2193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc33f3ccfcf303333ffb00330c0cc03f3
noncomputable def c2193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcffcf300f0c33c33cf
noncomputable def c2193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2193trl c2193trr
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2193t⟩
theorem c2193tll_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tll.values = true := by
  decide +kernel
theorem c2193tlr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tlr.values = true := by
  decide +kernel
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c2193tll c2193tlr (by decide +kernel) c2193tll_closed c2193tlr_closed
theorem c2193trl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trl.values = true := by
  decide +kernel
theorem c2193trr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trr.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2193trl c2193trr (by decide +kernel) c2193trl_closed c2193trr_closed
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 4909921597
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e03f04c002300fb300133ff03001303f0003003fc000fc03ff000c1
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 4910081597
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e0c00b3002300f80fc133ff000c1303f0003003fc000fc03ff0c002
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 4910241597
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffe00ff8c3fe300f8c002000f8c0fe003040ffc33ff000fc000c00ff0303f00fc1
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cf0ffcf33f303fcc03f30c0cf30330cfcf3ff3
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 4910721597
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff803fe30ff8c03e300c8003e303f800c133ff33001303f0003003fc000fc03ff00fc1
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cf0ffcf33f303fcc03f30c0cf30330cfcf3ff3
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 4910881597
noncomputable def c2198tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f04cffc00304c0fc000c00ff0003f00ffc
noncomputable def c2198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff8c0fe00ff8003ecc0c8f032fc0c8c03e
noncomputable def c2198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2198tll c2198tlr
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2198t⟩
theorem c2198tll_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tll.values = true := by
  decide +kernel
theorem c2198tlr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tlr.values = true := by
  decide +kernel
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2198tll c2198tlr (by decide +kernel) c2198tll_closed c2198tlr_closed
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 4911041597
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffe00ff8c3fe300f8c032000f8c0fe003040ffc33ff000fc000c00ff0303f00fc1
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cf0ffcf33f303fcc03f30c0cf30330cfcf3ff3
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 4911521597
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e03f04c032300f830c133ff000c1303f0003003fc000fc03ff330c1
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 4911681597
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e0c3cb30f2300f80fc133ff000c1303f0003003fc000fc03ff0c032
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 4911841597
noncomputable def c2202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff0c3fc03ff0c0fc000c00ff0003f003fc
noncomputable def c2202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff803fe30ff8c03e03f04c032000f8c0fe
noncomputable def c2202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2202tll c2202tlr
noncomputable def c2202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc33f3ccfcf30f30c0cf30330c3cc03f3
noncomputable def c2202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcffcf300f0c33c33cf
noncomputable def c2202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2202trl c2202trr
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2202t⟩
theorem c2202tll_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tll.values = true := by
  decide +kernel
theorem c2202tlr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tlr.values = true := by
  decide +kernel
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2202tll c2202tlr (by decide +kernel) c2202tll_closed c2202tlr_closed
theorem c2202trl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trl.values = true := by
  decide +kernel
theorem c2202trr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trr.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2202trl c2202trr (by decide +kernel) c2202trl_closed c2202trr_closed
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 15148801597
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304f3fc3fff000fc000c00ff03c0f0f0fc
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033000f803fe03ff803f3
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 16428809597
noncomputable def c2204tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c0fc30ff3c3fcf00f000fc000c3c03003fc0c0fc
noncomputable def c2204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd03f04f00d3c33400c133ff3cffc0fff0f0c1
noncomputable def c2204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2204tll c2204tlr
noncomputable def c2204trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f303ff83033cc0cfc03e0ff34ffcd000f803fe
noncomputable def c2204trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0c3fc33ff03ffc3ff30cfccf3f303fccfff3
noncomputable def c2204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2204trl c2204trr
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2204t⟩
theorem c2204tll_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tll.values = true := by
  decide +kernel
theorem c2204tlr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tlr.values = true := by
  decide +kernel
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2204tll c2204tlr (by decide +kernel) c2204tll_closed c2204tlr_closed
theorem c2204trl_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204trl.values = true := by
  decide +kernel
theorem c2204trr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204trr.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2204trl c2204trr (by decide +kernel) c2204trl_closed c2204trr_closed
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 16428849597
noncomputable def c2205tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03c3c0ccf03f3c000f0303c000c003f003fc00c3c
noncomputable def c2205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d3f034330d3cc34f00d003040fc10c0343c0d
noncomputable def c2205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c2205tll c2205tlr
noncomputable def c2205trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc03fe03ff830333ff34003e3c334fccd3cf340c3e
noncomputable def c2205trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff033fc3cff0cffc00ff0fccc00f300fcc30ff
noncomputable def c2205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c2205trl c2205trr
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2205t⟩
theorem c2205tll_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tll.values = true := by
  decide +kernel
theorem c2205tlr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tlr.values = true := by
  decide +kernel
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c2205tll c2205tlr (by decide +kernel) c2205tll_closed c2205tlr_closed
theorem c2205trl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205trl.values = true := by
  decide +kernel
theorem c2205trr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205trr.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c2205trl c2205trr (by decide +kernel) c2205trl_closed c2205trr_closed
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 16428865597
noncomputable def c2206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f040ffc0fff000c10c3f003fc000c00ff0003f033fc
noncomputable def c2206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e3ff34003e0c0f8f3cd0c334f0cd0cf343fcd
noncomputable def c2206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2206tll c2206tlr
noncomputable def c2206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0cc30f33c3cc0ffe03cf83f3e00ff83033
noncomputable def c2206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffcfff33cfcc0ff30ffcc30ff
noncomputable def c2206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2206trl c2206trr
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2206t⟩
theorem c2206tll_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tll.values = true := by
  decide +kernel
theorem c2206tlr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tlr.values = true := by
  decide +kernel
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2206tll c2206tlr (by decide +kernel) c2206tll_closed c2206tlr_closed
theorem c2206trl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trl.values = true := by
  decide +kernel
theorem c2206trr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trr.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2206trl c2206trr (by decide +kernel) c2206trl_closed c2206trr_closed
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 16428889597
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcff7f0fd3cff7f03d03f04f03d3c3f7fffcfc3f3f3fcfc0f00030fc0c00ff0003f000c1
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3ff0c3fc303300fcc03feffff4003e03ff8f0ff
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 16428905597
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89a80075c50008000123aaf780075c50001168c805ef780075c54d5e001d716af580078cc4d56001e33000200078a4000000006000001e2d1807bd6001e3300000003201
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226a03c5ebc04480f1ab77bde03c5ebeaf780f17af4d5e03c5ebdeb98000383aae60000e0d355800099e7bd6000267aaf5800099e01120000e0c00000f1693
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568513678) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 10 3 5 0x89aa6afabdef7bd355d5eb7bd602240020000), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568513678) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 16428929597
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f433fd3c0f400c103f0430fd03ff003fc0cff000fc000c00ff00c3f03ffc
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff03fcc30ff0cffc0ffe0c0cc003e0fff4fffd00ff803f3
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 16428937597
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff430fd3c3f403fd003040fc1000c00ff0003f0f03d
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03f30c3fc33ff00ff80ffe0fff4fffd000f83033
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 16428953597
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f03d3c3f400c1000c00ff0003f00fc1
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033000f803fe03ff803f3
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 17708961597
noncomputable def c2212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc00307f0fc0fff0fffc003f3c0fc000c3c03003fc0f0fc
noncomputable def c2212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe0cffbf03e3c3fbf0fe000fbc03efc3040fc1fc008f03e
noncomputable def c2212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2212tll c2212tlr
noncomputable def c2212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcf3033fc0cc03f33fffbfffefcff80ffe0fff83033
noncomputable def c2212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff0c3fcf0fffc3fff3ff
noncomputable def c2212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2212trl c2212trr
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2212t⟩
theorem c2212tll_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tll.values = true := by
  decide +kernel
theorem c2212tlr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tlr.values = true := by
  decide +kernel
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2212tll c2212tlr (by decide +kernel) c2212tll_closed c2212tlr_closed
theorem c2212trl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212trl.values = true := by
  decide +kernel
theorem c2212trr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212trr.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2212trl c2212trr (by decide +kernel) c2212trl_closed c2212trr_closed
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 17709121597
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21880000c0800000032010001178c804c43000020100000000600000262f180000800262b1b330000201
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11604c66fc00001317935cda000269c8b980096c69b660000c08002000058e000898bd6380458000483
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2637646791426) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 10 3 5 0x26d991735cda022db331886998843100020000), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2637646791426) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 17709281597
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11604c66fc00001317935cda000269c8b980096c600080001638002262f58e0116000120db330000302318c0000c0a66300003020000000c8040000000180000098bc60000200098ac0001178c8066d98000302
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 9 3 5 0x4db322e6b9b4045b666998c63180020000), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 17709761597
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfef0f80fe00f83c1f008c3ef3f00fc33f0c3c00c03f0f0f00c1
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc330fcfffe0ff8ffe30cfc3f
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 17710081597
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3ef00803ef0fbcfc03040fc00c03f033f03c1
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc330fcfffe0ff8ffe30ccc3f
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 17710241597
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef00803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 17710721597
noncomputable def c2218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3073001fc004f0fc000c00ff0003f3f0fc
noncomputable def c2218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fbf03e3c3f8003e300cbc032fc0c8f03e
noncomputable def c2218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2218tll c2218tlr
noncomputable def c2218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3033fc0ccfffe3cffbf3fe03ffbfffe
noncomputable def c2218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff3ff0ffff33ff0c3fff0ff0cffcf3ff
noncomputable def c2218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2218trl c2218trr
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2218t⟩
theorem c2218tll_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tll.values = true := by
  decide +kernel
theorem c2218tlr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tlr.values = true := by
  decide +kernel
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2218tll c2218tlr (by decide +kernel) c2218tll_closed c2218tlr_closed
theorem c2218trl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218trl.values = true := by
  decide +kernel
theorem c2218trr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218trr.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2218trl c2218trr (by decide +kernel) c2218trl_closed c2218trr_closed
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 17710881597
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 17711041597
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 17711361597
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
