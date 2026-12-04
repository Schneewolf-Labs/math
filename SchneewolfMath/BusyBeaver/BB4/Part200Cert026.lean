import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2153M : Machine 4 := unpackMachine4 2156647257
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c0ff33c33cf3f3fc3f833fefcfcff03ef03c803f2003c40030f00330031fc0c8f0fe
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 2156647457
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303e3c0cbf03200fcb3031000c0c03cf00f000f1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33c33fe303fbc0fe3c3f80ff3
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 8556647237
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc4f0cfc300f10fc33f000c00f0c3c030c
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefff83f333fbcfef0c83f2f0f83fe
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 8556647257
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc320fc73f1fccbf0c03c430c00c03303c330f1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf0fccccf0f3fcfe3ffbf3effcbc3e33fbffe
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 8556647277
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2fc300f100c030c3c33c32
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333fffe33fbcfe3ff83f3
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 8556647297
noncomputable def c2158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7330c3cc33f30c30c33c30c000c0030cc0c30330c
noncomputable def c2158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f8303ecc0fbf03ec0fc8c3f23c0cbf03200fcbc3f2
noncomputable def c2158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2158tll c2158tlr
noncomputable def c2158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fccc0f3f03cc0ff3fcff800f30cffb33fe3cffb00f3
noncomputable def c2158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33cfff3f3fcc3ff3cffcffff3
noncomputable def c2158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c2158trl c2158trr
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2158t⟩
theorem c2158tll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tll.values = true := by
  decide +kernel
theorem c2158tlr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlr.values = true := by
  decide +kernel
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2158tll c2158tlr (by decide +kernel) c2158tll_closed c2158tlr_closed
theorem c2158trl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trl.values = true := by
  decide +kernel
theorem c2158trr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trr.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c2158trl c2158trr (by decide +kernel) c2158trl_closed c2158trr_closed
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 8556647337
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203c7c32fcc830c3c30c0c00c000cf033f0c
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c3f3333fccff3f8ffef0fbf3e33fbffe
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 8556647377
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcbff2fccbc323ccbcf200cbf0c03c430c00c03303c30c32
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c3f3033fccffffbcfe3ffbf3ef0f8f3e33f80f3
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 8556647397
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf20fc8f3230cbc32fccbf0c0c30f0c30300300cc000cf0300f1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033cc0ff03cccf0fcfffe00cfcfefcf8cfe3ff800f
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 8556647457
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf13fc7ff1fcf00f100c033c3cf0cf1
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff83f3333c3fef0f8cfef3f8ffe
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 8556647477
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff2fcc8cf2f3cbf3c03c433c00c03303cf3c32
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cffefff8cfef0fbf3ef3f83f3
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 8556647497
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c83f2f0fbf3c00c033c3cf00f1
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333fcf33ffbffe33cc3f3
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 8556647537
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3203c43f13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe0fcfccff3fbf3e33fbff2f3c83f2f0f8ffe
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 8556647577
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3e03cbcf20fc80f1f0c8f3c00c033cfcf3f32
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
noncomputable def c2167M : Machine 4 := unpackMachine4 8556647597
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83f2fccbcf2ffcbf3c03c433c00c03303cf3c32
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fffe03cfcfefcf8cfe3ff83f3
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 14956647297
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fbf03200fc800f1000c3300cfc0333032
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ffc0ff3c3fc0ff30cff8c033f00ccc0ff
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 14956647337
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff0fcccff3ff8cfef3fbffe0fc80f1f0c8c0c00c000cf033c3e
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 14956647457
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffffbcfe3ff83f3f0fbc320fcbc3100c3c3c03c4cfe
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 14956647497
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefff83f333f83f2f0f80f100c3c3cf0cbcfe
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 14956647537
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333ffcfe0fcbc3e33f8ffe
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 16236655217
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc0df0c8cf100c303003c7cf1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 21356647237
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f8c3f2f0fc803f2c03c7f032c0fcbf3ccccf30f3ccf03300030c0030c0cc0cf3000f1
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffffccf0ffcffcfcff30ffccfff3c3fcff3fe03fcf33fefc3f833fe3cff8cff3
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 21356647277
noncomputable def c2175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c733cc3cf33f3cc30f33c3cc000c003ccc0f3033cc
noncomputable def c2175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8303ecc0fbf03ec0fc8c3f23c0cbf03200fcbc3f2
noncomputable def c2175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2175tll c2175tlr
noncomputable def c2175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fccf3fefcff80ff3fc3f833fe303fbc0fe3c3fb33fe
noncomputable def c2175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff0c3ff30ff3c3fcfff3f3fcc3ff3cffcffff3
noncomputable def c2175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c2175trl c2175trr
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2175t⟩
theorem c2175tll_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tll.values = true := by
  decide +kernel
theorem c2175tlr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tlr.values = true := by
  decide +kernel
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2175tll c2175tlr (by decide +kernel) c2175tll_closed c2175tlr_closed
theorem c2175trl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trl.values = true := by
  decide +kernel
theorem c2175trr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trr.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c2175trl c2175trr (by decide +kernel) c2175trl_closed c2175trr_closed
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 21356647337
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbf32ff303cc3f300f13c33c0c0c3000c00c03303033f0c
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff83f3f3fccfef3fbc3e0fcbff2fcf8ffe
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 21356647377
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c8332fccbcf20fc7fcc03c43cc00c03f03f33c32
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc0f30fcfcff3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 21356647397
noncomputable def c2178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00c00f00fc0ccc
noncomputable def c2178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbcf20fcbf3203c43f1f0c8cf2
noncomputable def c2178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2178tll c2178tlr
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3fc3f3fff8333f3fbc3efcf8cfe3ff833f
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178tll_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tll.values = true := by
  decide +kernel
theorem c2178tlr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tlr.values = true := by
  decide +kernel
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2178tll c2178tlr (by decide +kernel) c2178tll_closed c2178tlr_closed
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 21356647477
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff0fcccff3ff8cfef3fbffe0fc80f1f0c8ffc00c03fcfff3c3e
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 21356647497
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc320fcbffc00c03fc3ff00f1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc3f3f3f8ffefff8cff
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 21356647537
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4ffc00c03f00ff3ffc
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffef0f8cfef3fbffe
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 21356647577
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333fcffef3f83fefffbc3ef0c83f2fff00300ff0ffc03c4cfe
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 21356647597
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c83f23ff3ffc00c03f00ff00f1
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 2159847257
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23c3c7f0f1f03cb0031000c3c030f003000f1
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf03fcff00f3c33cf3f30cff8f3fefcffbf3f3
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 2159847457
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f830f1cc3c403f2f00f33031000c0c030300f000f1
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cfcc03c30cfcc33c33fe00ff8c3fef0ff80ff3
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 8559847237
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c0c0c30f0cc3c03f000c303003c33f0
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf0ff8ffe3fc43f233f83f3
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 8559847257
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f1c3c73f13c3303100c03303033331
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3c3f33fc8cfe3ffbc0f
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 8559847277
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcbc3ec3cbc3203c83f203c4f0cfc33c0c00c0c0c0c33032
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3333ccf3f3cfffef3f8ffef0cc3f3
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 8559847297
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf0cf0cff8f033303cff03200fcb330c000c0330c003c7303e
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 8559847337
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3ff83f3fc3c0f10fc8c0c00c000c3c30cfe
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 8559847377
noncomputable def c2191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc300f100c830c00c0c0cf030f0c
noncomputable def c2191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cf803ef3c83f2ffc8c3e
noncomputable def c2191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2191tll c2191tlr
noncomputable def c2191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fcccc33f3f8ffefffbc33
noncomputable def c2191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0fcfff3f03cccf
noncomputable def c2191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2191trl c2191trr
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2191t⟩
theorem c2191tll_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tll.values = true := by
  decide +kernel
theorem c2191tlr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tlr.values = true := by
  decide +kernel
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2191tll c2191tlr (by decide +kernel) c2191tll_closed c2191tlr_closed
theorem c2191trl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trl.values = true := by
  decide +kernel
theorem c2191trr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trr.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2191trl c2191trr (by decide +kernel) c2191trl_closed c2191trr_closed
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 8559847397
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fcc00ffc3c3f233f8f0c00c0c0c03c4ffe
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 8559847457
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0fcccfe3ffbc0fffc40f1f3c4f3c00c0c3cf0c43f2
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 8559847477
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fcbc32fcc8cf20cf0f3c00c033030f00f1
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0fffc8cfe3ffbf0f
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 8559847497
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfef0c83f2f0f8f3cfcf3c3c00c0c3c0cf00f1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03cccff3cc3f3fffbc3333ccff3
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 8559847537
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fcccfe3ffbc0f0fc40fc03c4c3c00c03f03cf03f2
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 8559847577
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f80f20fc8f3c00c003c30f00f1
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3ff83f3303cf0f
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 8559847597
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcffc3c3f3f03c0cf33f80f10fc8c3c00c03303cf0ffe
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 14959847237
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff3fe0cff8f3fe03fccf0f1fc3c7f00c000c3c030003c403f2
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 14959847277
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0fffc3cff0333c3cc0ff3fc0fbf03200fc800f1000c3f00cf00c833fe
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 14959847297
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ff3c3fc0ff3300cfc033303ff303200fcbf00c000c3300c003c433fe
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 14959847337
noncomputable def c2202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc03f20cff80ff33c033f00c000c0000c0c03000f1
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2202t⟩
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  decide +kernel
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 14959847377
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff0cffbf03303fcc03f23c0f800f1000c3f00cfc0cbf03e
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 14959847477
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff0cff80ff33c3fff032000c3f03c003c403f2
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 14959847497
noncomputable def c2205t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03303fccf0fffc0c803f2000c3f03c003c433fe
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2205t⟩
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  decide +kernel
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 14959847537
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0ff33c3fcf3ff03fc833fe003c40ff100fc83ffe
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 14959847597
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff0cff80ff3003c40030fc0f003f2
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 16239855217
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff3fe0cff8f3fe03fcff0f1fc03400f1000c3c0303c3c403f2
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 21359847237
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcbc3f200fc800f1c03c703f23cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcfff30ffcf3ff3fffcf0ff333fcff3feccff8f3fe03fcfcff3
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 21359847277
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf3303cc30f33c3cc30333c0cc000c000ccc033003cc
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f8c3f2f0fc8003e3c0c803f2fcf3000f1c03c703f2
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff333fcff3fe0c0cc0ff30cffb33fec03f8c0fef03f8f3fe
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0fffffcc303f0ffcf3ff33ffcf303f
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249843) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249843) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 21359847337
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3ff83f3fcfc0f10fc8ccc00c030c3f30cfe
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 21359847377
noncomputable def c2212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332ff300f1f0c83cc00c0cccf330fcc
noncomputable def c2212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3ef3c83f2ffcbc3e
noncomputable def c2212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2212tll c2212tlr
noncomputable def c2212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc33f3f8ffefffbf33
noncomputable def c2212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c2212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2212trl c2212trr
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212tll_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tll.values = true := by
  decide +kernel
theorem c2212tlr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tlr.values = true := by
  decide +kernel
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2212tll c2212tlr (by decide +kernel) c2212tll_closed c2212tlr_closed
theorem c2212trl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trl.values = true := by
  decide +kernel
theorem c2212trr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trr.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2212trl c2212trr (by decide +kernel) c2212trl_closed c2212trr_closed
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 21359847397
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcffe0fcc33f0fc80f10fc4ccc00c00f03f30cfe
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 21359847477
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f1f0c83f20ff0ffc00c0cfcf3f3ffc
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3ffc33f3f8ffefff83f3
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 21359847497
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffe0fcfc3f03c43f200c0cfc3ff0cfe
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 21359847537
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fcccfe3ffbc3f0fc4ffc03c4cfc00c03f00ff03f2
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 21359847577
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcffe0fcccff33f80f10fc83fc00c0cfc3ff03fe
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 21359847597
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffe0fcfcff0fc80f10fc4cfc00c03f03ff0cfe
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 886343257
noncomputable def c2219tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff300fccc3f30cfcc30f3033cc000c003ccc0f3333cc
noncomputable def c2219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fdcc0f4f03d003f700f13c0c7f031003c4303d
noncomputable def c2219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c2219tll c2219tlr
noncomputable def c2219trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe00fcb03f230fcb03fd0c3f730fd00ff4c3fd
noncomputable def c2219trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3fcccff30ffccf3fe3c3f833feccff80ff3
noncomputable def c2219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2219trl c2219trr
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2219t⟩
theorem c2219tll_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tll.values = true := by
  decide +kernel
theorem c2219tlr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tlr.values = true := by
  decide +kernel
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c2219tll c2219tlr (by decide +kernel) c2219tll_closed c2219tlr_closed
theorem c2219trl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trl.values = true := by
  decide +kernel
theorem c2219trr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trr.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2219trl c2219trr (by decide +kernel) c2219trl_closed c2219trr_closed
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 886263437
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4f3fcfcff00ffc3c3f3f0fc000c3f030fc0f033fc
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc33fe3cfcff3f3f03c803f2f0034f0cdfc337f0fe
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 886271437
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30ffb0fe33fb3fec0fbfcd0fc83cd3337ccd3f340fe
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 886295437
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f23f37fcd33f8ccdf337ffc0ff0ffc03c43cd
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 886303437
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc40f13ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbfcd03c8cfef337f0d333430d3037c0d3c34fcd
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 886311437
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f3fcf833e3cf8cfeff37ccd3f343f1fff00f133343f2
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 886343437
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfe3ff83f2f0f4cfdf3f4cfe
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 886375437
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffef3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 886383437
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ff8ffd33f7cfd0ff7ffd
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 886391437
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff83f20fc4cfdf3f4cfe
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 886255457
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ea60001837ba9800060d003a3bc6ba00e58ef1ae873963bc6ba00000003281739c3bc57500070ef15d4039c3bc57501dd0003994000000006035360000180000032e7a91cbd00039dc
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1dd00778ce0000329d20c0048065c9e000178d5dd4000006538272f401de3380e58077d45739601df5157a98003bb1039d78d5cb5ce75e3572deea6000eec400e8065d65
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1977833261) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771de201940018000), (unpackWindows 11 3 5 0x741dd397aeea6bd4dce701ce001ce72c0e58000), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1977833261) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 886263457
noncomputable def c2230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff03ffccfff0cffc03ff30ffcf3ff0f3fc0cff333fc30ff0003000ff303fcf0ff3f3fc
noncomputable def c2230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf34f0cd0c33730cdfc334c0cd30037c00dc03c40031c00c400f1c0037c0cd
noncomputable def c2230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2230tll c2230tlr
noncomputable def c2230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffb33fe3cffbf0fecc3f8f0fe0cffbc3f2c0fc8c3f2f03c800f2c03c8c0f200fc830fe
noncomputable def c2230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c2230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2230trl c2230trr
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2230t⟩
theorem c2230tll_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tll.values = true := by
  decide +kernel
theorem c2230tlr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tlr.values = true := by
  decide +kernel
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2230tll c2230tlr (by decide +kernel) c2230tll_closed c2230tlr_closed
theorem c2230trl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trl.values = true := by
  decide +kernel
theorem c2230trr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trr.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2230trl c2230trr (by decide +kernel) c2230trl_closed c2230trr_closed
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 886271457
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe3ffb0fe0fcb03e03f8cfe
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 886335457
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c3c30f0f03fc
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333fbcfe3ffbffd33f7cfd3ff43f2
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 886343457
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfe3ff83f23ff7ffd33f8cfd03c7c3dfff00300ff0ffcf0c7cfd
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 8566247497
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ef0c83f2fff03fc3ff00f133f0f3cfcf3c3c00c0c3c0cf3cfc
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fff3f03fccf0fcccf3f3cfffef3f8ffef0ccff3
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 889455457
noncomputable def c2235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff0c3fc03ff0c0fc000c0c030300f003fc
noncomputable def c2235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc40ff10ffc433f1003c430f1cc3c733f1
noncomputable def c2235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2235tll c2235tlr
noncomputable def c2235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc83fcdcff3733cd0c33730cd0cf340fcd
noncomputable def c2235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccffe0fff833fe303f803fe30ff80ffe
noncomputable def c2235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2235trl c2235trr
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2235t⟩
theorem c2235tll_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tll.values = true := by
  decide +kernel
theorem c2235tlr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tlr.values = true := by
  decide +kernel
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2235tll c2235tlr (by decide +kernel) c2235tll_closed c2235tlr_closed
theorem c2235trl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trl.values = true := by
  decide +kernel
theorem c2235trr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trr.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2235trl c2235trr (by decide +kernel) c2235trl_closed c2235trr_closed
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 889535237
noncomputable def c2236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c0cc000c3000c3033033cc
noncomputable def c2236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff43ffdcfff4cffdc03c40ffdc3ff7cffd
noncomputable def c2236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2236tll c2236tlr
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3feccff8f3fef0fc803f2c0fc8c3f20cff80ff3
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2236t⟩
theorem c2236tll_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tll.values = true := by
  decide +kernel
theorem c2236tlr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tlr.values = true := by
  decide +kernel
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2236tll c2236tlr (by decide +kernel) c2236tll_closed c2236tlr_closed
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 889535277
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3fe3ff8cfec0fb0fe0ff83fd0fc4ff103c40303330fcc33c43f2
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 889535457
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333fbcfe3ffbffdf3f43fd3ff43f2
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 889543217
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333fbffd0fcbcfe0ff4cfdf3f40f100c3c31f0f4ffd
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 14975847297
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ff03ffc33fe300cc0ff3003c73032000c3300c0cf3003f2
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 2) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 14975847497
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fc0ffffc0cc0ff33c3fff03200fc833fc000c3f03c003c433fe
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 2179047237
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb3cc03c70f103330cc00c000cc0303cc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3fcfff3ffc83f3cfccccf
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 2179055257
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf340f200340f1c3c40cdcf330cc0f3300c00c000c0330031
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 2179063257
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f203370f100343cd00c43cccf300cc00c300cc3300f1
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 2179079257
noncomputable def c2245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43cccf300cc00c000cc0330cc
noncomputable def c2245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fc83cdc3c400d03340f2
noncomputable def c2245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2245tll c2245tlr
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccf033cccf0f3fff3cfccff3f0cfff200ccc330fcc00f
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2245t⟩
theorem c2245tll_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tll.values = true := by
  decide +kernel
theorem c2245tlr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tlr.values = true := by
  decide +kernel
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2245tll c2245tlr (by decide +kernel) c2245tll_closed c2245tlr_closed
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 2179103257
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310f333cc00c40cc00c300ccc330cc
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3430d03343f1ccc40f1c3c400d
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2c3c8cf2f3cb3f2
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 2179119257
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3f30333c0cff033c003403f2000c0c0cc003c4c033
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 2179135257
noncomputable def c2248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc330ccc0f30c0c00c0c30c0300cc
noncomputable def c2248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f70f100c703103c403d
noncomputable def c2248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2248tll c2248tlr
noncomputable def c2248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c2248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2248trl c2248trr
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tll_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tll.values = true := by
  decide +kernel
theorem c2248tlr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tlr.values = true := by
  decide +kernel
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2248tll c2248tlr (by decide +kernel) c2248tll_closed c2248tlr_closed
theorem c2248trl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trl.values = true := by
  decide +kernel
theorem c2248trr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trr.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2248trl c2248trr (by decide +kernel) c2248trl_closed c2248trr_closed
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 2179151257
noncomputable def c2249tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1c00f40031c00c400f1f0030c0cc000c0000c30033c0cc
noncomputable def c2249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fccc3f2f0fc803f3f03c803f2003cb00f2303cb03f2
noncomputable def c2249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2249tll c2249tlr
noncomputable def c2249trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff33ffcccff3f3fcc3ff3fcfcc0ff30cfcf33f33cfcf0ff3
noncomputable def c2249trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcc33cf0cf0033f00cf0c33ff0cf
noncomputable def c2249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c2249trl c2249trr
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2249t⟩
theorem c2249tll_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tll.values = true := by
  decide +kernel
theorem c2249tlr_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tlr.values = true := by
  decide +kernel
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2249tll c2249tlr (by decide +kernel) c2249tll_closed c2249tlr_closed
theorem c2249trl_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249trl.values = true := by
  decide +kernel
theorem c2249trr_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249trr.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c2249trl c2249trr (by decide +kernel) c2249trl_closed c2249trr_closed
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 2179159257
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033c0fc8c3f2f0fcb00f1c00f7c0cc000c0c0cc003c403f2
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffffcc33cfccf3c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 2179183257
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf203f43fdcfc70f10fc403d00c43cccf300cc00c300cc3300f1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 2179191257
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f203f70f100f43fd00c43cccf300cc00c300cc3300f1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 2198247277
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c03ce03fcf0c0e00fcb000ec3c3830f13333000f103cc00030300c0cc30303300cf1
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 2230247277
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc4c3cc33f3000f103fc0cff0000c0c0f030fc0c0cc
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f0ffe03fcc33cfc03fb03fe00fc80ff2c00f80ffe
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 2233447277
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff100fc8c3f1303c403f103fc40fcc33f3003cc000c0c0cc30f3000f1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0ff303ffb0ffe0cf3f00fe00ffb003e03fc83ff2003fb03fe
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 2179047297
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8033cfcb0f10fc8ff2cf330cc0f3300c00c000c03300f1
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3003f3f3f0cc3f33fcc0cf
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 2179055337
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03373cc03c43f2cc3300c0c30f3000c0c3000330cc
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 2179063337
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331c3333cc00c700c00c0c303cc330c
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fc83f3333c0cd0fc400d0c340f2
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 2179079337
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc0fc300ccc30f3000c0c300cc00f0
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf003c30f333c3f203c43f103343f3
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 2179095337
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc80f103343f3c33300ccc3033000c0c303cc33cc
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 2179103337
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03c80f103343f2cf3330cc330f3000c0c30c030331
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 2179135337
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c0fdcf300f10fc8f0c303330c003003030c0f30c0330cc
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 2179175337
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03f40f10fc43f2c33300ccc30f3000c0c300fc33cc
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 2179183337
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83f103f43f3cf3330cc330f3000c0c30c0300f1
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 2179191337
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c40fd0fcf30cc330f3000c0c30c0333cc
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 2179199337
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c40fd0fcf30cc330f3000c0c30c0333cc
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 2198247357
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03380f10fc83f330c70cccf3300c00c0330cc30f31
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 2201447357
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc80f103c80ce0cc73cc30c730c00c300cc330f31
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 2230247357
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc80f10fc40fe30c70cccf3300c00c03f0cc30f31
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 2233447357
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03f83f10fc83f33cc73cc30c730c00c300cc3300f1
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 2198247377
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc03c730cc03030cc3330f0cfc033000c3030ccc000c
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20f38c323fc40323cc80f3
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 2201447377
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1cf3330cc330331c0333f0003333000c3030c3c030c
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20f38f3200c8c3203c80f3
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 2230247377
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1c33030ccc333cc00303f0cfc333000c3030c3c300c
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20ff8c323fc40323cc80f3
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 2233447377
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c70cc0c3330ccf333f0003333000c3030c3c300c
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c3f20ff8c323fc40323cc80f3
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 2198247397
noncomputable def c2275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ccfc300c0c3333000c30300cc30f0
noncomputable def c2275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c4ff1ffc40f1fc330cccf30cf1
noncomputable def c2275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2275tll c2275tlr
noncomputable def c2275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ccff33f3ccc333f3bfce00cfc33
noncomputable def c2275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f003cc0ff03cccf
noncomputable def c2275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2275trl c2275trr
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275tll_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tll.values = true := by
  decide +kernel
theorem c2275tlr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tlr.values = true := by
  decide +kernel
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2275tll c2275tlr (by decide +kernel) c2275tll_closed c2275tlr_closed
theorem c2275trl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trl.values = true := by
  decide +kernel
theorem c2275trr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trr.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2275trl c2275trr (by decide +kernel) c2275trl_closed c2275trr_closed
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
