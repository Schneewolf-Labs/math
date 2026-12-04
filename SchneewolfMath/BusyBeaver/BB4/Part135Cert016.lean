import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2156M : Machine 4 := unpackMachine4 4014667217
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf0c007c3000c0c3033c30c1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f33f8c3ef0fbcfe3cc8332ccc8c32fff7032f0cbf32
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 4078667217
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3fbc033ccbf32c0c8332ccc8c3e
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 4142667217
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03fcfe000f003fcc8c3e0ccb3323cc8cfe
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 4334667217
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc307cf00307c3000c0c3033c0c3d
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f33f8c3ef0fbcfe3cc8332cccb0323ff7ffdf0cbf32
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 4398667217
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03fc3e33fbcfe3ccbf32c0c8332ccc8c3e
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 4462667217
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccfef3fbc033ccbf32c0c8332ccc8c3e
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 4590667217
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff0f8cfef3f8f32fcc8332fff7032ccc8c3e
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 4654667217
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff7c010304cf000c0c30f3c30c1
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fc3e33fbcfe3ccbf32c0c8332ccc8c3e
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 4718667217
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03ccfe30fbc3ef3fb3323ccbc32fff70320ccbf32
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 4782667217
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3fbc333ccbf32c0c8332ccc8c3e
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 4974667217
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f40c1c304cf000c0c30f3c00fd
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff0f8cfef3f8f32fcc8332fff7032ccc8c3e
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 5038667217
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3fbc333ccbf32c0c8332ccc8c3e
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 5102667217
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033fc33f03f0cff3f8c3e33f803e3ccbf32c0f8c33
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 5230667217
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfec00ff320ccb3323cc8cfe
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 5294667217
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f40c1000700133c003030c3c30f3c30c1
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00fc0333f8c3ef0fbcfe3cc8332ccc8c3200cb032f0cbf32
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 5358667217
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03ccfef3fb0033ccbf32c0c8332ccc8c3e
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 5614667217
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f403d30f7c3d3007c0100c3c3033c00c1
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03ccfec00cc0300f8c3e30cbc320ccbc3e
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 5870667217
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f33fbcfec0cff3230fb332fff43323ccbc3e
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 5934667217
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43320ff73fd3ff7c010307cf000c0cf030070c1
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff3fb03330ccc3ef0f803e3ccbf32c0f8cfe
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 5998667217
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40c1c304cf000c3c30f3c0cfd
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccfef3fb0333ccbf32f0c8332cccbc3e
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 6190667217
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc0f0cc8cfef3f83fd3ff7cf000c0cf00307ffd
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 7726667337
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ff433233f8c0c00c0cf000300c1
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 7726667397
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0cc8cfe003c0c100c0cf030303fd
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 7726667537
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3c03f0ff000c0cf00fc0c3c
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cffe0ff433233fbc0f
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 7726667577
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c80fe33f80c10ff403c00c0cf030f0332
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 7726667597
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033c33233fbc0f30f00c100c033033c03fd
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 9134667217
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f700100c3c3033c00c1
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef00c3320ff4c32f0cbc3e
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 9198667217
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc307cf00307c3000c0c3033c0c3d
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f33f8c3ef0fbcfe3cc8332cccb0323ff7ffdf0cbf32
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 9262667217
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdf0f4cfd0ff40c1c304cf000c3c30f3c0c3d
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0ff3f8003c00ff32f0fb332f0c83323cc8cfe
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 9454667217
noncomputable def c2185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc030cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  decide +kernel
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 9518667217
noncomputable def c2186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef00cc3ef0c8332f0fbcfdf0f4cfd0304030f0c0cf030f43fd
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2186t⟩
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  decide +kernel
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 9582667217
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c3033c003d
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fc3e30cbc320cc8cfe
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 9710667217
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 9774667217
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f7c0100c3c3033c00c1
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0ccc3e0ff7c320ccbc3e
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 9838667217
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 9902667217
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 10094667217
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 10158667217
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0cfc3ef0c833233fbcfdf0f4cfd0304030f0c0cf030f43fd
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 10414667217
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef00cc3ef0c8332f0f83fd33f7cfdc004030f0c0cf00304c32
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 10478667217
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03fc3e33fbcfe3ccbf32c0c8332ccc8c3e
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 10734667217
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef00cc3ef0c8332f0fbcfdf0f4cfd0304030f0c0cf030f43fd
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 10990667217
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3e0cc8c3e33f8cfdf3f4cf000c3c3003043fd
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 11054667217
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03cc3ef0f8cfe03043fd00c0cf0f004332
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 11118667217
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff0f833230f8cfe0ff4cfdf3f4cf000c3c300307c32
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 11630667217
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0ff433200c0cf00304cfe
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 11694667217
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40c103f4cfd33c000100c0c30f0c3001
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c003f00c00f30fbc3e30cbc320cc8cfe
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 11758667217
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003cc03f00f00f000ccfef3fbf32ccc8f3230fb003
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 11950667217
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0ff433200c0cf00304cfe
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 12014667217
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fd33c000100c0c30f0c00c1
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c003f00c00f30fbc3e00cbc320cc8cfe
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 12270667217
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4cf000c0c30f0c00c1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03330fbc3e33fbc33
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 12334667217
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf83fd0ccbc0100c0cf030040c1
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc33f0f8cfe00cfc33
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 12398667217
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfd0ff40c100c3c3033c0cfd
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0330ccbc3e33fbc33
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 12590667217
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0f043fd0cc8ff000c00f033c00c1
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 14254667217
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 14318667217
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3ff0f8cfef3f8f32fcc8332fff7032ccc8c3e
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 14382667217
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ffcfe000f003fccbc3e0ccb3323cc8cfe
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 14574667217
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 14638667217
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0ffc3e0cc8c3e33f8cfdf3f4cf000c3c3003043fd
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 14702667217
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfe0ccbc3ef00ccfdf3f4cf000c3c3003043fd
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 14830667217
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0ccbc3e33f8cfdf3f4cf000c3c3003043fd
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 14894667217
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3ff0f833230f8cfef3f40c133f4cf000c3c30f0043fd
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 14958667217
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3ef0c833233f8cfdf3f4cf000c3c3003043fd
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 15022667217
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0ccbc3e33f8cfdf3f4cf000c3c3003043fd
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 15214667217
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0ccbc3e33f8cfdf3f4cf000c3c3003043fd
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 15278667217
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfe0ccbc3ef3f8cfdf3f4cf000c3c3003043fd
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 15534667217
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f700100c3c3033c3c01
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef00cc3e30cbc320ccbc3e
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 15598667217
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff7c010304cf000c0c30f3c30c1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ffc3e33fbcfe3ccbf32c0c8332ccc8c3e
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 15662667217
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0cc83fdcff4ffdf0040c100c0cf0f3c30c1
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc003c00fc03f0f8cfe3ccbf3230fbcfe
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 15854667217
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f7c0100c3c3033c00c1
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef00cc3e0ff7c320ccbc3e
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 15918667217
noncomputable def c2225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0fcc3ef0f8cfe03043fd00c0cf0f004332
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  decide +kernel
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 15982667217
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0f8cfef00c3fd0ccbc0100c0cf00304c3e
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 16110667217
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3ff0f833230f8cfef3f40c133f4cf000c3c30f0043fd
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 16174667217
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fcc3ef0f8cfe03043fd00c0cf0f004332
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 16238667217
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc3330fbc320ccbc3ef3f40c133f4cf000c3c30f0043fd
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 16302667217
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fcc3ef0f8cfe03043fd00c0cf0f004332
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 16494667217
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3e0cc8c3e33f8cfdf3f7c0100c0cf003043fd
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 16558667217
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff0f8cfef3f83fd0ccbc0100c0cf00304c3e
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 16622667217
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100c3c3033c00c1
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fccfe0cc8c3ef0fbc33
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 16814667217
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 16878667217
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fccfe30fbc3ef3fb3323ccbc32fff70320ccbf32
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 16942667217
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40c1c304cf000c3c30f3c0cfd
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ffcfe000f003fccbc3e0ccb3323cc8cfe
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 17134667217
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 17198667217
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc3ff0f833230f8cfe0ff4cfdf3f4cf000c3c300307c32
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 17262667217
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f8332f0fbc030ff4cfdf3f4cf000c3c300307c32
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 17390667217
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3ef0c833233f8cfdf3f4cf000c3c3003043fd
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 17454667217
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc3330fbc320ccbc3ef3f40c133f4cf000c3c30f0043fd
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 17518667217
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3ef0c833233f8cfdf3f4cf000c3c3003043fd
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 17582667217
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3ef0c833233f8cfdf3f4cf000c3c3003043fd
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 17774667217
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3ef0c833233f8cfdf3f4cf000c3c3003043fd
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 17838667217
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33f8332f0fbcfe0ff4cfdf3f4cf000c3c300307c32
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 17902667217
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33f8332f0fbc330ff4cfdf3f4cf000c3c300307c32
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 18094667217
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 18158667217
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc033ccbf32c0c8332ccc8c3e
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 18414667217
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 18670667217
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0ccbc3e33f8cfdf3f4cf000c3c3003043fd
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 18734667217
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fcc3ef0f8cfe03043fd00c0cf0f004332
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 18798667217
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3ef0c833233f8cfdf3f4cf000c3c3003043fd
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 20526667237
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3300c1c30700c00c0cf0f3c0ccc
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcc8cfef3fb3323ff7ffd0cc8f32
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 20526667297
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cfec0fc0c100c0cf033303fd
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 20526667337
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33233fbc3f33300c100c0cf00c303fd
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 20526667397
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04fcc0304ff000c00f033c0ccc
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0cc8cfe3ff833f
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 20526667497
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33233f80c100c0cf033f03fd
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 20526667537
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccfe0ff43323ff80c10ff0ffc3fc003033c03f033f03c1
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 20526667557
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33233f80c100c0cf033f03fd
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 20526667577
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00c10ff4cfc00c0cf03fc03fc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33f83fe3ff8cff
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 20526667597
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffcffe0cc8cfef0fc3c13ff00c13fc003033c03f033f03fd
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 21934667217
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 21998667217
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f40c1c304cf000c0c30f3c00fd
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3ff0f8cfef3f8f32fcc8332fff7032ccc8c3e
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 22254667217
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbc030cc83fdf0cbc3e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 22510667217
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0ccbc3e33f8cfdf3f4cf000c3c3003043fd
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 22574667217
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3e0cc8c3e33f8cfdf3f7c0100c0cf003043fd
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 22638667217
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc3ef0c833233f8cfdf3f4cf000c3c3003043fd
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 23086667217
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0cc8cfe030403033c03fd
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 24494667217
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3233f7cfd0ff70010304cf000c3c303fc00fd
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc030f0ccfe30fbc3e3ffbc3f
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 24558667217
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0cc80fe33f80c100c0cf03fc03fd
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 24750667217
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83fd0cc8ff000c033033c00c1
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 25134667217
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83fd3ff4332f0040c100c0cf03fc0cfd
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 25198667217
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff33f83fd0cc8ff000c0cf00304ffe
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 25390667217
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10ff4ff000c0cf00fc00c1
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83f3f0ffcff
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 2613067297
noncomputable def c2275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc330cf000c0c30f0c3cf0
noncomputable def c2275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c1cf30fcc00070c1
noncomputable def c2275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2275tll c2275tlr
noncomputable def c2275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8c320cc80320ff73fd3ff7032
noncomputable def c2275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033fcfe30fbc3e33f800f
noncomputable def c2275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2275trl c2275trr
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2275t⟩
theorem c2275tll_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tll.values = true := by
  decide +kernel
theorem c2275tlr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tlr.values = true := by
  decide +kernel
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2275tll c2275tlr (by decide +kernel) c2275tll_closed c2275tlr_closed
theorem c2275trl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trl.values = true := by
  decide +kernel
theorem c2275trr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trr.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2275trl c2275trr (by decide +kernel) c2275trl_closed c2275trr_closed
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 3893067297
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043cc03043f000c00f033c0ff0
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033ccfe0cc803e03f83fe
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 15413067297
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cc3c33003ccc0f3330f0000c3f0300c3c0f0f0
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd0c0f7303d3c3f400c10cf3333cccc00700c1
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230ccb33fd30ff7c3fd0cff4f032
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fff00fc00ffc03ff30fef00fbf03e0c3f8f0fe
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 16693067297
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f43fd03073cc3f330c133300ccc330cf000c3c30f3c03cc
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f33fbcfec0fcf3230f83323ff4c32cccbc3e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 2613067497
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f703d33f40c1fff3001c3073fcf3f03fcf3c0030f0c0cf033f0ffc
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf33fbf32f0fbcfecccbc320ccbffdcff4ffd30c8f32
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 3893067497
noncomputable def c2280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccb03e33f80c100c0cf00ff03fd
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2280t⟩
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  decide +kernel
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 15413067497
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43fcf0040c103f0cfc00c3c3033c3cfc
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfe30ffc3f0cc8c3ef3f43fdf0cbc3e
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 16693067497
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fccfef0fc3320ff7c32f0f8cfd0ff00c133f0030f0c0cf0f3f3cfd
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 181067597
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e0ff433233f83fc0304ff000c0cf003f00fd
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 2619467297
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33ff03333ccc33c3cf000c0c30f0c0ff0
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7cfd0ff73fd03f70fd03070c100f4cfd
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230f83f2cfc8ff2ccc8f32c0c8c320ccbf32
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cffefffb00ff3f83fe03fb0fe33fb3fe
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 7739467297
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0cc8fcc03040fd33c0ff000c0c303cc0ccc
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf33f83fe30f8f3e03f8ffe
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 10299467297
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd3f300c133f4ff0ffc0cf000c3c30f3c0ccc
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf3ffbffec03ccfef3f83f20cc8f32f0f83fe
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 15419467297
noncomputable def c2287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f730fd3ff33ffcc00304f3ccfcf3030f0000c3f0300cf303fcc
noncomputable def c2287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc8f03e0ffcb3ff23ffc8f03200ccb33fdfc3f403fdcfff40ff2
noncomputable def c2287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2287tll c2287tlr
noncomputable def c2287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff80ffe0cffb33fe3cff803fe30ff8f0fe0c3fb30fefc3fbc3fe
noncomputable def c2287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3fffc0ff30fffc3ff3fffbfffef3ff83ffecfff8c0ff
noncomputable def c2287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2287trl c2287trr
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2287t⟩
theorem c2287tll_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tll.values = true := by
  decide +kernel
theorem c2287tlr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tlr.values = true := by
  decide +kernel
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2287tll c2287tlr (by decide +kernel) c2287tll_closed c2287tlr_closed
theorem c2287trl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287trl.values = true := by
  decide +kernel
theorem c2287trr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287trr.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2287trl c2287trr (by decide +kernel) c2287trl_closed c2287trr_closed
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 16699467297
noncomputable def c2288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c0ff000c3c3033c3ff0
noncomputable def c2288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffd30c83fdc304cfdf3f73fd
noncomputable def c2288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2288tll c2288tlr
noncomputable def c2288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfeffc8c3ef0fb3f23ccbf320fc8ff2
noncomputable def c2288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c2288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2288trl c2288trr
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2288t⟩
theorem c2288tll_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tll.values = true := by
  decide +kernel
theorem c2288tlr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tlr.values = true := by
  decide +kernel
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2288tll c2288tlr (by decide +kernel) c2288tll_closed c2288tlr_closed
theorem c2288trl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trl.values = true := by
  decide +kernel
theorem c2288trr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trr.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2288trl c2288trr (by decide +kernel) c2288trl_closed c2288trr_closed
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 20539467297
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0ff83f233f8ffe0ff4fcc0304ff000c0cf03330332
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 2619467497
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcc004cfcf3f0ffcf3c0ff000c3c3033c3ff0
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdc30703dc3f43fd
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8ff2ffc8c3efcc83f20ccb3323ccb3f2
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fffef03fccf0ffb3fec3f8cfef3f8ffe
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 10299467497
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203043fd0cc8cfc00c0cf03fc0ffc
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3fe3cf80fe33f8ffe
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 15419467497
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdfff4cfd0307c3df3f4cfc3ff0cf000c3c303fc3c01
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0fc0fe33f8c3e0cc83f2f0fbcfe
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 16699467497
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80c133f7cfd3fc0cfc00c3c3033c0ffc
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 20539467497
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0ff83f233f8ffe0ff4ffc0304ff000c0cf033f0332
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 21819467497
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8cfd0ff4ffd33f0ffc00c0cf03fc00c1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fef0f8cfef3f8ffe
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 23099467497
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0ff83f233f8ffe0ff4ffc0304ff000c0cf033f0332
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 1342667297
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cc8cfe003c0c100c0cf003303fd
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 2622667217
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffd33f40fdc3f43fd00f40c1c304cf000c3c30f3c303d
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3fc3e33f8f320ccb33230fbcfe
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 4030667217
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc30403dc0f7cf000c3c3033c00c1
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0ccb3323cc8ffd33f43fdcff4c32
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3f3f80c3c30f0fe30fbc3e03f8cfe
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcf0cfc3033cccf
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 4158667217
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83fd00c80c100c0c3033c00fd
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c330f80fe33f83c3
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 4670667217
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c320307c3d00c3c3033c0cfd
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fccccff33ccf3f0f80fe33fbcf3
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 4798667217
noncomputable def c2302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f803ec0f8c3eccc8f32fff70320ccbf32
noncomputable def c2302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2302tll c2302tlr
noncomputable def c2302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf333fbcfe03cfcf3
noncomputable def c2302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c2302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2302trl c2302trr
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2302t⟩
theorem c2302tll_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tll.values = true := by
  decide +kernel
theorem c2302tlr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tlr.values = true := by
  decide +kernel
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2302tll c2302tlr (by decide +kernel) c2302tll_closed c2302tlr_closed
theorem c2302trl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302trl.values = true := by
  decide +kernel
theorem c2302trr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302trr.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2302trl c2302trr (by decide +kernel) c2302trl_closed c2302trr_closed
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 5246667217
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0ff433200c0cf00304cfe
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 5310667217
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf33f833230f80030ff40c103f4cf000c0c300004032
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 5374667217
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000cc3e33f800f00c80fd0ff4cf000c0c300304332
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 5886667217
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03330f8cfe003c0fd0ff4cf000c0c300304332
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 5950667217
noncomputable def c2307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c130f7c3df3c0c0100c3c3033c00c1
noncomputable def c2307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7c32
noncomputable def c2307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2307tll c2307tlr
noncomputable def c2307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cfcfec0fbc3e33f8033
noncomputable def c2307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c2307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2307trl c2307trr
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2307t⟩
theorem c2307tll_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tll.values = true := by
  decide +kernel
theorem c2307tlr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tlr.values = true := by
  decide +kernel
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2307tll c2307tlr (by decide +kernel) c2307tll_closed c2307tlr_closed
theorem c2307trl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307trl.values = true := by
  decide +kernel
theorem c2307trr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307trr.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2307trl c2307trr (by decide +kernel) c2307trl_closed c2307trr_closed
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 6014667217
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8ffd0ff73fd30c80c1c304cf000c3c30f3c0cfd
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3c00fc03fcfef0f8cfe00cc0cf
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 14142667237
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40c1c3043fdc030ccc00c0cf0f3c3ccc
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffffcc8cfe0ccb3323ccbcfe
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 14142667457
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c010307c3d30f3c3c00c3c3033c0cfc
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0ff33ffcff30fbc3e0ff7c320cc8cfe
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 15422667217
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff0fbc320cc8cfef3f7c3d33f4cf000c3c3003043fd
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 18110667217
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfd0ff700100c3c3033c00c1
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3ffc030ccbc3e33fbc3f
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 18174667217
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332c0c83323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffc0330fccfefcc8c3ef3f80ff
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 18430667217
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40c100c3c3033c0c3d
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3ffc030ccbc3e33fbc3f
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 18686667217
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff0cfc3e33fbc3f0ff4cfdf3f4cf000c3c300304332
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 18750667217
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfff3ffc3ff0ccc3f03ffc3e0cc8c3e030403033c3c010ff4cfe
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 18814667217
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfff3ffc33f0f8cfef0ffc32f3f43fd0304030f0c0cf033f4332
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 19134667217
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f833233f80c100c0cf00ff7c33
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 23102667237
noncomputable def c2319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf33c0cc0cf33000c000c030f0cc3c0c0cc
noncomputable def c2319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8c3fdf0ff403fdfcf3000c1c030703fd
noncomputable def c2319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2319tll c2319tlr
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fff03ff30fff30fefffc830fe00fff3ff2f3fc83ff2c3fc8c332f0cc80ff233fc8fff2
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2319t⟩
theorem c2319tll_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tll.values = true := by
  decide +kernel
theorem c2319tlr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tlr.values = true := by
  decide +kernel
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2319tll c2319tlr (by decide +kernel) c2319tll_closed c2319tlr_closed
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 23102667457
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203fc803fd3cff4fffd0fff000c1000c030f00cff0f0fd
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcf0ff00ffcf3fffcff83ffe0c3fbf0fe0cffbfffe
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 23102667497
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 24510667217
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0f0c0fd0ff4ff000c0cf00304332
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 25150667217
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83fd3ff40c100c0cf03fc0cfd
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 1281875237
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff32333f332fff43323ccb3fdc3043fdc03003033c3cf00304ffd
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 1288275257
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdf3070c133040fd0007cf0c030c3000c303033c00c1
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3b30e3c38c0ffccb3323ccb032fff40320cc830e
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 1291475257
noncomputable def c2326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00700c3030001f0c0cf000c303030c3cf0
noncomputable def c2326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdc304cc1f3070fd
noncomputable def c2326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2326tll c2326tlr
noncomputable def c2326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32fff4032c0cbc32
noncomputable def c2326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cf0ec3c830ecc3bf0e
noncomputable def c2326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2326trl c2326trr
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2326t⟩
theorem c2326tll_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tll.values = true := by
  decide +kernel
theorem c2326tlr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tlr.values = true := by
  decide +kernel
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2326tll c2326tlr (by decide +kernel) c2326tll_closed c2326tlr_closed
theorem c2326trl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326trl.values = true := by
  decide +kernel
theorem c2326trr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326trr.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2326trl c2326trr (by decide +kernel) c2326trl_closed c2326trr_closed
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 1301075257
noncomputable def c2327tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x380037900554fe490301555f9240caa9a0001e40155000040c00000000601555000018000017e486001550f9240c
noncomputable def c2327tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa68dfc7e0045577f2f2011572fcbc8aa9a01f1f801150dfcbc8002a3e4b6a000abf92da8045401f2f201153dfcbc8
noncomputable def c2327tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059338128) c2327tlll c2327tllr
noncomputable def c2327tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15550f977f05554f7bdfc15555def7f05555cbbdfc1555006f7f0aa9b77f1f82aa6f2fc7e05554000dfc15550def7f0
noncomputable def c2327tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaaa01bf8a4000486fa9daaaa000f8a4000724320155557e5dfc2aa400002010000000c804000006fa9d
noncomputable def c2327tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465992706032) c2327tlrl c2327tlrr
noncomputable def c2327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2930977523680) c2327tll c2327tlr
noncomputable def c2327trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1553f8fab500237e5f8a4155000fab505543e3ead40088f97e29aaaaf7bf8a6aaaddefe29aaabcbbf8a4008bf97e29
noncomputable def c2327trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15500046a20001c96e354000006438200012190e0aaa45dfcc49aa9001f3126aa40dfcc49aa90f7f3126aa472fcc49
noncomputable def c2327trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91636693685) c2327trll c2327trlr
noncomputable def c2327trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa800353f0554f7f25581555dfc956aaaa00014fc155007c9560554fe61a881555f986a20001cbf25181550dfc956
noncomputable def c2327trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x237e495bc0088f9256f0022fe495beaaaddfc53faaaa01f14feaaa8dfc53faaaaf7f14feaaaf2fc53f
noncomputable def c2327trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2938385727) c2327trrl c2327trrr
noncomputable def c2327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91552843426) c2327trl c2327trr
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932000882217) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1cbf2efe3dfc1bf801f2fcbbf971f2f7e49fc90f92e5df77bdef78def00dfc90c0018000), (unpackWindows 5 3 5 0x5555002a00441550000), c2327t⟩
theorem c2327tlll_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tlll.values = true := by
  decide +kernel
theorem c2327tllr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tllr.values = true := by
  decide +kernel
theorem c2327tll_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059338128) c2327tlll c2327tllr (by decide +kernel) c2327tlll_closed c2327tllr_closed
theorem c2327tlrl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tlrl.values = true := by
  decide +kernel
theorem c2327tlrr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tlrr.values = true := by
  decide +kernel
theorem c2327tlr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465992706032) c2327tlrl c2327tlrr (by decide +kernel) c2327tlrl_closed c2327tlrr_closed
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2930977523680) c2327tll c2327tlr (by decide +kernel) c2327tll_closed c2327tlr_closed
theorem c2327trll_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trll.values = true := by
  decide +kernel
theorem c2327trlr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trlr.values = true := by
  decide +kernel
theorem c2327trl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91636693685) c2327trll c2327trlr (by decide +kernel) c2327trll_closed c2327trlr_closed
theorem c2327trrl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trrl.values = true := by
  decide +kernel
theorem c2327trrr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trrr.values = true := by
  decide +kernel
theorem c2327trr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2938385727) c2327trrl c2327trrr (by decide +kernel) c2327trrl_closed c2327trrr_closed
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91552843426) c2327trl c2327trr (by decide +kernel) c2327trl_closed c2327trr_closed
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932000882217) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 1304275257
noncomputable def c2328tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf5b41e400038ed0790000f0b41e426a6800079000000000601535000018004d400010300038003790
noncomputable def c2328tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1683e67400056d0201000001be674000000320104d5685ab001355ab6ac09a90000080400042d0201
noncomputable def c2328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82947041984) c2328tll c2328tlr
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x275b414fc0098ed053f00270b414fe6a9800053f0001685a1380005ab684e0026000d4fc13500046a200000190e080005a0438200275b56ca40098ed0b2900263b56ca4009c2d5b2904d4003e6d4135007684e
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656839940905) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16adad0b0076adab0b5476ad6d085a03b400018000), (unpackWindows 4 3 5 0x9aa6004c1350000), c2328t⟩
theorem c2328tll_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tll.values = true := by
  decide +kernel
theorem c2328tlr_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tlr.values = true := by
  decide +kernel
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82947041984) c2328tll c2328tlr (by decide +kernel) c2328tll_closed c2328tlr_closed
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656839940905) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
