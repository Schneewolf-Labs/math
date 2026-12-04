import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c2179M : Machine 4 := unpackMachine4 1193489437
noncomputable def c2179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c33c0ff000f333000c0c300cc0f30
noncomputable def c2179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3304fc130340c1ccf0c013c070c1
noncomputable def c2179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2179tll c2179tlr
noncomputable def c2179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c2179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3fe33cf0fec0f833eccf83fe
noncomputable def c2179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2179trl c2179trr
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2179t⟩
theorem c2179tll_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tll.values = true := by
  decide +kernel
theorem c2179tlr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tlr.values = true := by
  decide +kernel
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2179tll c2179tlr (by decide +kernel) c2179tll_closed c2179tlr_closed
theorem c2179trl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trl.values = true := by
  decide +kernel
theorem c2179trr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trr.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2179trl c2179trr (by decide +kernel) c2179trl_closed c2179trr_closed
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 1193489457
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8cf3c0fb03200f83fe33040c1c30733c00c033c3004ccd
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 1193489497
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c033c3004ccd
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 1193489537
noncomputable def c2182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0cf000f303c3cc00f000c0330ccc30f0
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0f073c13f070c13004f010304cc1
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2182tll c2182tlr
noncomputable def c2182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb032cccb0f20f373cd03370cd3334fcd
noncomputable def c2182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ffb3fe33cc0fec0f833eccfb0fe
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2182t⟩
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tll.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tlr.values = true := by
  decide +kernel
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trl.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trr.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 1193489557
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c34ccd3f070c13304c0d3c0733c300703c00c003c0cf00c1
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc3feccfb0fecff803ec0fb0f2c0cb332cfc833e
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 1193489577
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff300ff80ff2000f830f3300c830cd0f3343001000c0033c003040cf2
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 1193489597
noncomputable def c2185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc0ff300ff80ff2000f830f3300c830cd0f3343001000c0033c0030403f2
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2185t⟩
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  decide +kernel
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 1193497217
noncomputable def c2186t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc30f3033cc003e00fc80ff200ff8c0320c3343ccd0030400300c0040c0100c340332
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2186t⟩
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  decide +kernel
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 1193505217
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8cf3ccfb03e0cf83fec0c8cc133340c100c0c01c30403e
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 2473513217
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0ff803e03f8cf333343c13034c0100c00f00307032
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 8873513217
noncomputable def c2189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c10cc333000c303030c0f30
noncomputable def c2189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb032ccc80f2c334ccd3034f0d0334fcd
noncomputable def c2189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2189tll c2189tlr
noncomputable def c2189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0ccc0fec3f83fec0f833ecfc8ff200fb33e
noncomputable def c2189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f0c3f30fcfccff33ccccf30fcc00f
noncomputable def c2189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2189trl c2189trr
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2189t⟩
theorem c2189tll_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tll.values = true := by
  decide +kernel
theorem c2189tlr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tlr.values = true := by
  decide +kernel
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2189tll c2189tlr (by decide +kernel) c2189tll_closed c2189tlr_closed
theorem c2189trl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189trl.values = true := by
  decide +kernel
theorem c2189trr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189trr.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2189trl c2189trr (by decide +kernel) c2189trl_closed c2189trr_closed
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 15273513217
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320c3343ccd00f343001000c030f00f3c000c1
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03f303fcc0f3303fc8003e00ff830f3
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 21673513217
noncomputable def c2191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23f37032ccc8ccd0f34c0dcf04fc13c373cd
noncomputable def c2191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2191tll c2191tlr
noncomputable def c2191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff833303fb0fe0ffb03e0cf8ff20fcb3f200fb33e
noncomputable def c2191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f0cff33fcfccff33ccccf30fcc03f
noncomputable def c2191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2191trl c2191trr
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2191t⟩
theorem c2191tll_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tll.values = true := by
  decide +kernel
theorem c2191tlr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tlr.values = true := by
  decide +kernel
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2191tll c2191tlr (by decide +kernel) c2191tll_closed c2191tlr_closed
theorem c2191trl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trl.values = true := by
  decide +kernel
theorem c2191trr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trr.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2191trl c2191trr (by decide +kernel) c2191trl_closed c2191trr_closed
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 1193529237
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc304cc1f304c0100c3030f0300c1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fec0c803ec0fb3fe
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 1193529277
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe00f83fefff8cfdf3f4c0100c3c0c0307032
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 1193529337
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe33cccfdc0c803ef030c0100c000c30300c1
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 1193529357
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe33cccfdc0c803e30040c100c3c30f030c3d
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 1193529377
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cc3fe30fbc3e3ffb03233f7cfdf004030f030c01030403e
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 1193529437
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff803e0ffbffef3f40c133f7c3c00c3c303007032
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 1193529457
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff803e0ffbffef3f40c133f4c0100c3c3cf007032
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 1193529497
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f4c0100c3c30f0f00c1
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccffe33fbcfe0ffbffe
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 1193529537
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300f80fe0ff8ffd0f04c3d33f7032
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 1193529557
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c3c3c3004cfd
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 1193529577
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4c0100c3c30f0f00c1
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cc3fe00f8cfef3f8ffe
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 1193537217
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff803e0ffbffef3f7c3d33f7c0100c0c010307032
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 1193545217
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffbc3e0ffbffec0c8cfdf3f7c0100c0c01030403e
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 2473553217
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f40c100c303030070c1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffff8cf3f3cf3fe00fb03e0ff8ffe
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 15273553217
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3ffff83fe3ff8cf3c0c8cfdf3f4c0100c3c30030403e
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 1193569237
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe33cccfdc0c803e0f30c0100c000c03300c1
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 1193569257
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30040c10f040cc00c00f00fc03cc
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300f80fe0ff8ffd03f4cfd0ff7032
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 1193569277
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8cf3c0c803e03f80c130f43cc00c00cc3004cfd
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 1193569337
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc3cc03f000c0330ccc33f0
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f070c13004f010304cc1
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb032cccb0f20ff73fd03f70fd33f4ffd
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ffb3fe33cc0fec0f833eccfb0fe
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 1193569357
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f300f80f20fc83fe3ff40c133f4c0100c03cc0c07032
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 1193569377
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30c3cc0cf3000f803f203fc803fe300c830fd0f3f43001000c003cc003040f32
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 1193569397
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30c3cc03f300ff80ff2000f80f33300c830fd0f3f43001000c003cc003040cf2
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 1193569437
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc03e33f7cfdc0c83fe
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 1193569457
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c03fc3004cfd
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 1193569477
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4c01f0040c10ff0ffc00c0cfcf3f3ffc
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf333fbcfec0c803ef0f83fe
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 1193569537
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303f83fec0c8cfd3ff403e0f04c0103040fc00c03f00ff0c3d
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 1193569557
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ffdc0c80fe30f40c10f043fc00c00fc3004cfd
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 1193569577
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f30fc803e0ff8cfd3ff4c0100c03fc0307032
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 1193569597
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f30fc803e0ff8cfd3ff4c0100c03fc0307032
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 1193577217
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ffdc0c80fe33f4c3d03f40c100c0c010f043fd
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 1193585217
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc03e0ff8cfd00c0c010307032
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 8873593217
noncomputable def c2223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c2223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2223tll c2223tlr
noncomputable def c2223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0cfb33ec3f803e0fcb3f23fcb03e
noncomputable def c2223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c2223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2223trl c2223trr
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2223t⟩
theorem c2223tll_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tll.values = true := by
  decide +kernel
theorem c2223tlr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tlr.values = true := by
  decide +kernel
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2223tll c2223tlr (by decide +kernel) c2223tll_closed c2223tlr_closed
theorem c2223trl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223trl.values = true := by
  decide +kernel
theorem c2223trr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223trr.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2223trl c2223trr (by decide +kernel) c2223trl_closed c2223trr_closed
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 21673593217
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33cc0ff03fb03200f83fe33f43c130f4c0100c03f00304ffd
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 2537441237
noncomputable def c2225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0c803e33ccc0100c000c03300c1
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2225t⟩
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  decide +kernel
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 2537441277
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c03e33cc0c100c00cc3007032
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 2537441297
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00f8cf3003c0c100c00cc3007032
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 2537441337
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c10033300cc000c0033030cc03001
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cf300f8033ecf304c032000f8c33e
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 2537441477
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf330f8cf30f3f03203070c1300403003f30fcf00403e
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 2537441497
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf33cc03ec0f8c0f33040c1c3040fc00c30303007032
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 3817489217
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc1cf30430c1cc3040cc10c0073001000c0033030cc000c1
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cf300f8033ec0334c032000f8c33e
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 5097449217
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf03f803ec0f8cf330370c13304c0100c30300307032
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 8937457217
noncomputable def c2233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304f010c073010304001c00733000c03303cc0c01
noncomputable def c2233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd3c340cdc334c0d0c3400dcf04fc1c03730d
noncomputable def c2233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2233tll c2233tlr
noncomputable def c2233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f833e0fcb3f200fb33203cb0323f340320ccb0f2
noncomputable def c2233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0fcf3f33fcc0f3c3cc3fe03fb0fecff8cf3
noncomputable def c2233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2233trl c2233trr
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2233t⟩
theorem c2233tll_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tll.values = true := by
  decide +kernel
theorem c2233tlr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tlr.values = true := by
  decide +kernel
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2233tll c2233tlr (by decide +kernel) c2233tll_closed c2233tlr_closed
theorem c2233trl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233trl.values = true := by
  decide +kernel
theorem c2233trr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233trr.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2233trl c2233trr (by decide +kernel) c2233trl_closed c2233trr_closed
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 8937465217
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd3034cc13f04f0d0304c013c0733000c03303cc30c1
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf33cf0fecff8ff30cf803ec0fb0f2c0cb332cfcb33e
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 8937473217
noncomputable def c2235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c013c040c10cc333000c303030c0f30
noncomputable def c2235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323334fcdc0c80cd3f04c0d3c370cd
noncomputable def c2235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2235tll c2235tlr
noncomputable def c2235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3fec0cf3330cfb33ecfc803ec0fb0fe
noncomputable def c2235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3f0cf0f3f00fcfccff3003c30f
noncomputable def c2235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2235trl c2235trr
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2235t⟩
theorem c2235tll_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tll.values = true := by
  decide +kernel
theorem c2235tlr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tlr.values = true := by
  decide +kernel
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2235tll c2235tlr (by decide +kernel) c2235tll_closed c2235tlr_closed
theorem c2235trl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235trl.values = true := by
  decide +kernel
theorem c2235trr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235trr.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2235trl c2235trr (by decide +kernel) c2235trl_closed c2235trr_closed
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 8937497217
noncomputable def c2236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304c010c073013cc000100c0330ccc3001
noncomputable def c2236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333730d3c340cdc034c0d3304fc1003430d
noncomputable def c2236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2236tll c2236tlr
noncomputable def c2236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cf83f2cfc803eccc80f200cb0320ccb0f2
noncomputable def c2236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f33fcc3cfc3cccf3c3fb3fe03cc3f3
noncomputable def c2236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2236trl c2236trr
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2236t⟩
theorem c2236tll_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tll.values = true := by
  decide +kernel
theorem c2236tlr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tlr.values = true := by
  decide +kernel
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2236tll c2236tlr (by decide +kernel) c2236tll_closed c2236tlr_closed
theorem c2236trl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236trl.values = true := by
  decide +kernel
theorem c2236trr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236trr.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2236trl c2236trr (by decide +kernel) c2236trl_closed c2236trr_closed
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 8937505217
noncomputable def c2237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323f370320ccb0cd3034f0d0334ccd
noncomputable def c2237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2237tll c2237tlr
noncomputable def c2237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccfb0fecffb03ec3cb3f200f833e
noncomputable def c2237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c2237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2237trl c2237trr
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2237t⟩
theorem c2237tll_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tll.values = true := by
  decide +kernel
theorem c2237tlr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tlr.values = true := by
  decide +kernel
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2237tll c2237tlr (by decide +kernel) c2237tll_closed c2237tlr_closed
theorem c2237trl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trl.values = true := by
  decide +kernel
theorem c2237trr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trr.values = true := by
  decide +kernel
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2237trl c2237trr (by decide +kernel) c2237trl_closed c2237trr_closed
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 8937513217
noncomputable def c2238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c10cc333000c303030c0f30
noncomputable def c2238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb032cccb0f2c334ccd3034f0d0334fcd
noncomputable def c2238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2238tll c2238tlr
noncomputable def c2238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cf3333ccc0f3c3fb3fec0f833eccf8333
noncomputable def c2238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30fcfccff3003f30f
noncomputable def c2238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2238trl c2238trr
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2238t⟩
theorem c2238tll_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tll.values = true := by
  decide +kernel
theorem c2238tlr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tlr.values = true := by
  decide +kernel
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2238tll c2238tlr (by decide +kernel) c2238tll_closed c2238tlr_closed
theorem c2238trl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238trl.values = true := by
  decide +kernel
theorem c2238trr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238trr.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2238trl c2238trr (by decide +kernel) c2238trl_closed c2238trr_closed
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 8937577217
noncomputable def c2239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4f3dcf04fc130f40fd
noncomputable def c2239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2239tll c2239tlr
noncomputable def c2239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ec0fb0f23ff7032cccb3f2
noncomputable def c2239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3f3fe03fb0fe0ff8cf3
noncomputable def c2239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2239trl c2239trr
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2239t⟩
theorem c2239tll_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tll.values = true := by
  decide +kernel
theorem c2239tlr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tlr.values = true := by
  decide +kernel
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2239tll c2239tlr (by decide +kernel) c2239tll_closed c2239tlr_closed
theorem c2239trl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239trl.values = true := by
  decide +kernel
theorem c2239trr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239trr.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2239trl c2239trr (by decide +kernel) c2239trl_closed c2239trr_closed
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 8937585217
noncomputable def c2240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c2240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2240tll c2240tlr
noncomputable def c2240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f833eccf803e0fcb3f23fcb03e
noncomputable def c2240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f30ffb3fe33cf3f3
noncomputable def c2240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2240trl c2240trr
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2240t⟩
theorem c2240tll_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tll.values = true := by
  decide +kernel
theorem c2240tlr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tlr.values = true := by
  decide +kernel
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2240tll c2240tlr (by decide +kernel) c2240tll_closed c2240tlr_closed
theorem c2240trl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240trl.values = true := by
  decide +kernel
theorem c2240trr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240trr.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2240trl c2240trr (by decide +kernel) c2240trl_closed c2240trr_closed
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 8937593217
noncomputable def c2241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f010304f3000c0330ccc0c01
noncomputable def c2241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfd3ff40fd3f04c3d3cf70fd
noncomputable def c2241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2241tll c2241tlr
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3cff30fcf3f3033f3feccfb0fec0fb0f2cfc803e0cf8cf3
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2241t⟩
theorem c2241tll_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tll.values = true := by
  decide +kernel
theorem c2241tlr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tlr.values = true := by
  decide +kernel
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2241tll c2241tlr (by decide +kernel) c2241tll_closed c2241tlr_closed
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 10217441217
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3c3f200f8cf3030703200c0c010c040f2
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 11497441217
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff300f3c30f3033cc03f3300c80f32000c0300100304003e
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 2) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 15337441237
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03200f8cf330040c100c300c33330c1
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 15337441277
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc03ec0f8cf303070c100c0ccc3007032
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 15337441337
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304c0320cc0430010f0043f010cf3030cc0f330030c000c00c3003c303fcc
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff0cfcc30f30f3cc3ff3000f8c3f233fc8c0f230cc8cf32333c80c3e
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 15337441377
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccfb03e0cf8cf3c0cb0c13304c0100c0ccc030403e
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 15337441477
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cfc3e33cc3ffc0cbc010307cfc00c0cfc300403e
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 17897449217
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323307cc1f0340c100c303030070c1
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3c0f8cfef3fbcf3
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 21737457217
noncomputable def c2250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010304ff000c03f0cfc0001
noncomputable def c2250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc33700dcf04fc10034c0d
noncomputable def c2250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2250tll c2250tlr
noncomputable def c2250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb032cf34fcd00c803e
noncomputable def c2250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcff30ffc3f303cf0f333cf3f3
noncomputable def c2250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2250trl c2250trr
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2250t⟩
theorem c2250tll_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tll.values = true := by
  decide +kernel
theorem c2250tlr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tlr.values = true := by
  decide +kernel
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2250tll c2250tlr (by decide +kernel) c2250tll_closed c2250tlr_closed
theorem c2250trl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trl.values = true := by
  decide +kernel
theorem c2250trr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trr.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2250trl c2250trr (by decide +kernel) c2250trl_closed c2250trr_closed
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 21737465217
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd0f073c13f04c0103073f000c03f03fc30c1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0ffb3fe33cf03e03fb032cf34fcd00fb0fe
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 21737473217
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f343c13034ccd3fc0c0100c0cf00fc00c1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cccf300f80fe0ffb03f
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 21737497217
noncomputable def c2253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c04001c0073f000c03f03fc0c01
noncomputable def c2253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdcc34f0d333700d3034fc10f073c1003430d
noncomputable def c2253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2253tll c2253tlr
noncomputable def c2253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33ecfc803ec0f80f2c3c833200cb032ccc83f2
noncomputable def c2253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3f3cfccff303cf0f3c3f83fecff8cf3
noncomputable def c2253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2253trl c2253trr
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2253t⟩
theorem c2253tll_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tll.values = true := by
  decide +kernel
theorem c2253tlr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tlr.values = true := by
  decide +kernel
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2253tll c2253tlr (by decide +kernel) c2253tll_closed c2253tlr_closed
theorem c2253trl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trl.values = true := by
  decide +kernel
theorem c2253trr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trr.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2253trl c2253trr (by decide +kernel) c2253trl_closed c2253trr_closed
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 21737505217
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc13fc0c0100c03f0cfc0f01
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8fcdc0c833233343cd3f04c0d3c373cd
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff80fec3f83fec0f833ec3cb3f200fb33e
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3f3c3cccf30fccff3
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 21737513217
noncomputable def c2255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb3f23f37032ccc8ccd0f34c0dcf04fc13c373cd
noncomputable def c2255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2255tll c2255tlr
noncomputable def c2255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f30ccf3333ccf0fe0ffb33ec0f833e03fb3fe
noncomputable def c2255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0fcf3f33fcc33f
noncomputable def c2255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2255trl c2255trr
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2255t⟩
theorem c2255tll_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tll.values = true := by
  decide +kernel
theorem c2255tlr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tlr.values = true := by
  decide +kernel
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2255tll c2255tlr (by decide +kernel) c2255tll_closed c2255tlr_closed
theorem c2255trl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trl.values = true := by
  decide +kernel
theorem c2255trr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trr.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2255trl c2255trr (by decide +kernel) c2255trl_closed c2255trr_closed
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 21737577217
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3fe33cc03e3ff703203f8cfd30f40fd03040300fc0c010f043fd
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 21737585217
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3ff03fb03200f83fe33f43c130f4c0100c03f00304ffd
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 21737593217
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33cc0ff03fb03200f83fe33f43c130f4c0100c03f00304ffd
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 24297441217
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00f8cf30fcf03200c0c0103043f2
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
