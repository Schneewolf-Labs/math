import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c183M : Machine 4 := unpackMachine4 11494261217
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cccf320c0f80f32c0cc8c332c3cc830323003430cd003c400303c0c30031c03c40332
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f3f03cf03f3f00cf0ffcc00cf00f3f0ff30cfcc0ff3c0fccccf30f3cc03f330fcccff3
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 11686261217
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0cc3e0c0cf0333370f1c03403100c3c3003c4c32
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 12006261217
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28a28000382000a0001a3805a000050d000a000e8d40029dd28d10000000ca0400039c82810000000060005680001802d140000a040005dc8281
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa775dd1c00039d77170001775dc5c05a00ee92b0000ebb900cb450007717000aebbae8805880eebca0001773900c0003aee717
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769452962) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbbaee75ceebbaeebb9c03b80038000), (unpackWindows 4 3 5 0x1685a280028000), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 2) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769452962) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 12070261217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83a0e080028003a35a28a0000e0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16803ba4acb4500077170000e945c5c0003907403000a0001a380029dd28d20000741d00c0004a2e403
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73171842) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xee93a51945c03ba2e420e8720e741c0038000), (unpackWindows 4 3 5 0x1685a280028000), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73171842) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 12262261217
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df3c003100c3c3033c00f1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3333ccc0cf30c8c3e0f373cd3f34333
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 12326261217
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c7cf1c0340f100c3c3000c70f1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3ccff33033c33330c8c3ef0fb333
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 12582261217
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28003b2d6230001f6e71bb000040d0000000ca0405b000040d0000e9c585518d9dd38d82d900000a071ba8000180000000006000558000180000a774e3637640000281
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16c03ba68f1bb00ee9a346360002a78b640007717dd90001dc5d88c3a7166db20a0000e0b0c400eec4d4618774d1140c400eec4d4636000ed54002800058e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1641886789) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ba603b80038000), (unpackWindows 12 3 5 0x4636c4631bb00b64618003376416c8c31006200028000), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1641886789) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 12646261217
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1c00c400f1c03c7f0f0000c0f0303c3c00031
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdff3c7000d300373cf1333c7ccf10f3c4fcf1
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333efcf3430320c0fb33cd0c33730cd0cf34f3cd
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033fc3330033f03333ccfbf33e00cccc333
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 12710261217
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93a4e080028003a35a28a0000e0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16803ba6acb4500077170000e9c5c5c0003927483000a0001a380029dd38d20000749d20c0004e2e483
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73175938) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xee9ba719c5c03ba2e4a4e9724e749c0038000), (unpackWindows 4 3 5 0x1685a280028000), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73175938) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 20518261277
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc30fc3c3f03c33003f0000c330303c0c303f0
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc4cff1f3fc40ff1c00c400f1c03c70ff1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc337c0cd0c334c00d3ffc7fff1c0034c0cd
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fff3fe003ff33fef00f8303e0cff8f3fe
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 20518261297
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc330c3f0f0fc0f0ccfc3c003f0000c0f0303c3c303f0
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff133fc7cff10ffc40ff1c00c400f1c03c70ff1
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3730cd0cf3733cd30337c0cdfffc7000d3003430cd
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fffcffbc03f003ff33fe0c0c8303e0cff8f3fe
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 20518261377
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3fc3ff0f0303f000c3c30f3c33f0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d3fc7ff100343f100c40f1c3c73f1
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3f37fcd30c83cdc334ccdf3373cd
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffffe03ffcfe3cfbf3e33f8ffe
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 20518261497
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff133fc700f1c00c400f103fc4c3f03c3f003f0000c0f030c0fc3f0fc
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffccff8f3fefc0fc30320c0f830cdcffc4c00dcc33433fe
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 20518261577
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3ff0f0f33f000c3c300fc0ff0
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34ff1ffc43f100c40f1c3c73f1
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c196tll c196tlr
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffffe03ffcfe30f8cfe3ffbfcdcf34fcdf3340cdc334ccd0f34c32
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 23206261217
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cd03370cd33370f1003403100c3c3003c700d
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcfc303ff0ff30f83c30fcb3f23fcb3c3
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 23334261217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c034ccd30c80f100c3c3000c70f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c33fc8c3e0f0cfc3
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 23590261217
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x467bc3dc2ac001f91405c000050d55b80002c740028003c352e140000a06dcb0000281000000006000568000180001e78cf7400000003281
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001a380005268382000149c4e080004674382000083a0e0800044e8382003078cd5b70a28000382e58a0000e0800050e8382
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104422382413) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1389d00c002d2749e20000741d00c0004d07403061519d2768b8546749da003003c66a805c00f19aa55b803c676800052749e2
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc2ac78ce9cc05c4e93a2b000078ce98c0029e33a63b72c001e25c0004e9389700013a4d00c18500078972e14001e25c00c4e93a2b
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82342915) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73877398) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa4e919d27499e33a4e203c693450e889d083a2743ce279a0e741c0038000), (unpackWindows 9 3 5 0x2adc01700062dcb61562e140c280028000), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104422382413) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82342915) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73877398) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 23654261217
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1193ce080028003a35a28a0000e0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa77c654cb4500077970000f8c9e5c0001d08403016803be2a800049e74030000f3a100c0002108403
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f191df18c9e03bd0841d0879d1279c0038000), (unpackWindows 4 3 5 0x1685a280028000), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 23846261217
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3733cd3cf3730cdf033430cd0cf34c00dc03c7000dc00c400303c0c00031003c4c0cd
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fffffcc00ffcffcfcff30ffccfff3c3fcc303e03fccc3f200fcb03f2f0fc8cff3
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 24294261217
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c034ccd30c80f100c3c3000c70f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3f33fc8c3e0fccff3
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 24486261217
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc0340f100c3c3000c70f1
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c33334c3230fb3c3
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 24806261217
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28a28000382000a0001a3805a000050d000a000e8d40029df28d10000000ca040003de82810000000060005680001802d140000a040005de8281
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa77ddf1c0003df7797000177dde5c05a00ef92b0000fbbd00cb450007797000afbbee8805880efbca000177bd00c0003eef797
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769588130) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbbeef7dcefbbeefbbde03bc0038000), (unpackWindows 4 3 5 0x1685a280028000), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769588130) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 24870261217
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83a0e080028003a35a28a0000e0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16803be4acb4500077970000f945e5c0003d07403000a0001a380029df28d20000741d00c0004a2f403
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73302914) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xef93e51945e03be2f420e87a0e741c0038000), (unpackWindows 4 3 5 0x1685a280028000), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73302914) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 25126261217
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f330f83f33fcfccdc034ccd03c4030f0c0031c3c4c32
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 25510261217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93a4e080028003a35a28a0000e0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16803be6acb4500077970000f9c5e5c0003d27483000a0001a380029df38d20000749d20c0004e2f483
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73307010) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xef9be719c5e03be2f4a4e97a4e749c0038000), (unpackWindows 4 3 5 0x1685a280028000), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73307010) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 3811877217
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03c3cf33ccc3ec0cc00f33370f1033403100c3c3003c4c02
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 2596197537
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5499b36bc2c520019af0054b66f6bc000ad9b669005880cd9a4000b37b669005a00cfba80000f6cde50b4500067940000d9bde500004def1800000000060005480001800000d9bc6000004db3794
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x162033d37805a000050f000b37bd23a8a28000302000a0001238002b66f48e000a000e8940003de32810001378ca04b450000281015336cdaf000299b37c40000000ca0400299f78d1
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22747494076) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136cded999b36cdf37bc067b66d9bda03340030000), (unpackWindows 5 3 5 0xb401625a280028000), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22747494076) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 2596197577
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28003c2582ae00570d400000032812e140000a06f8500002810000fd4e0555768000a98000a67ea780b850006794000000006000548000180be140019e520ab99fa9e0
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a067e953d57c000055782ae0019af805c000050f002067e953c002800048e0170033f4a950500cfbe95414fd4e17410500cfbe9c28a0000c0957c00cfd2a
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70128056413) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33f4033c0030000), (unpackWindows 11 3 5 0xabe005c415782a00042f85170a541408280028000), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70128056413) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 3812357217
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd300b00d0334ccd03c70f100c3c3000c400d
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00fc03c0cf0fcf3f300cc0f3c3ccff3
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 3813477217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c3e0334ccd0f370f1003403100c3c3003c700d
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cf333f3f33fcf0f3f0cc0f30fcc00f
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 2597797537
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x549db36bc2c52001daf0054b66f6bc000ad9b669005880ed9a4000b37b669005a00efba80000f6cde50b4500077940000d9bde500004def1800000000060005480001800000d9bc6000004db3794
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16203bd37805a000050f000b37bd23a8a28000382000a0001238002b66f48e000a000e8940003de32810001378ca04b450000281015336cdaf00029db37c40000000ca040029df78d1
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22747494076) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136cded99db36cdf37bc077b66d9bda03b40038000), (unpackWindows 5 3 5 0xb401625a280028000), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22747494076) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 2597797557
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c40fc00c3c30f0f30fc
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f8cfef3fbccd3fc7ff13334c32
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 2598117277
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33340f1c3c40cd3030ccc00c0c30f0c0031
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3fecff800f30f80fe30c8cf2c0fb0fe
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 2598117537
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15376ddaf0054bdb76bc015356ddaf005c02b7da801660ab6e90002b6edba40152dbbdaf30a88000a9c0000f6dde500005db77940000dbbc6000000000180015200006000005def1800000dbbde50002ddedba4
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5c000050f2e14001e25805982b74ee000b77bd23b0a28000382000a0001238002b6ef48e000a000f0940003de32810001778ca04b850000281000b56ddf30b3480156dc0000000ca04002d6fb9e1
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791616248772) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xadeedbd5b77b6e0055b77ddef6dda0ab6ef68000), (unpackWindows 5 3 5 0xb801665c280028000), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791616248772) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 3110277217
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3433103c70f133c3cf000c3c30fcc0031
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200cb03230cb3cd0334ccd0f34fcd
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf80030c0c33e3cc8cf230fb33e
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30f330c00fc03f30f
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 3814277217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230f80cd33343cd03c70f100c3c3000c400d
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cfcfccff303cf0f30fcc00f
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 4260677217
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f000f003003cc3e3337ccd000bc3e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 5028677217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f00c3cc03303308303e00ccf00020030800f1000c0f0300c33430c2
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 3878117297
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28003c257cac000f15400780fd94495aa001e5d0000000328195b603f64d000df63d93400000000600054800018095aa000060256df63d934
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x47addbedcac03f6b1b72b0000a9e0170001faaa56c0007eaa000a00012380001fb17962e140000e0ad850000382acac0000e09f2b0000a9e
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3791113960533) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280fd8e27cac03f63880f91fb1eda06e47ec7b6adb91fb1eda7cac7eb775b72b1faddd6001fd8f5b2800df63d6ca95b7d8f5b2ad590007eda
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb6e47ec6ddc0f90007b77b6e4001eddc1b91fb1b770170000143e56c000050f00011eb77b9f2b47addeedcad1eb77bad590000b1f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3791114983650) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2571210053322) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x763d01fa7ec40038000), (unpackWindows 14 3 5 0x256d801b95b002e372b3e5695ab6dc81b95ab203e4003c0028000), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3791113960533) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3791114983650) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2571210053322) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 3878117457
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032303c830cd3c337f0cd3cff3f3fc000c0f0300cff000f1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003cfffeffff8c00f0c0f80ffe0cfc8f3f2fcfc83ffe
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 4390277217
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32c00c800cd0c33403cd0c3c03cf0000c030303c0c000f1
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c0cc30003cc00f00cf800c30ccc8003e0c0f8c0c3
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 5668197217
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0f8003003f0023337ccd0008c3e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 6308197217
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcc3cf0ffc333000c3c300cc0f30
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2f334fcdff370cd33c7cf10334ccd
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcf80330ccfc3e0f0b3c230f8f3e
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 10019877217
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133343313cc7f31f3c0c3100c3c3033c3c31
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00ff008cc20f34fcdff37cc2
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 10148677217
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdf0080f10034ccdf3c0c3100c3c30fcc0f31
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0fc33f00f303f30f3cf8033030bcc230f8333
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 9126277217
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34c320c340cd333433103c403100c3c3030c400d
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf0f3c00fc03c0cf000c0c333c8ff230f83c3
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 9190277217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3343032003c4030d00334303100cc4f030000c03030000c40f31
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf3003c00cf0c33c303e0030c3ff20c3c833f2000f8000f
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 9382277217
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdf0c830d3cc40f13337cf0ffc033000c3c30fcc0c31
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfcc3f0cf333c0c30f0cc3ef3cbff23cfb00f
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 9766277217
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf00f30f8ccdf0cb0330c370f13034c3100c3c3003c730d
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 9830277217
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333fc3230f80f303c430d00c3c3030c4ccd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 10150277217
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300f333c0f30fc8c3e0fcc30d3334c3100c3c3003c7c32
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 10276197357
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3334c0230f803100c3c3000300f1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 10660677217
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e000c00f333400200c3c3003c4c02
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 11428677217
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023334fcd000bcf000c3c30fcc00f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003f00fcc3c0330308c3e3cf8333
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 10277797357
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb00f30c8cf23fc833103c40cc00c3c300f30ccd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 10278117257
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fb00f30c8c3e03f80f1c3c4c0c00c3c30c0c4ccd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 10278117457
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f33fbcfe30f8c32f0c80fe3337c3103c4c3c00c3c30f0f3ccd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 10406277217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0330cc00f0000c03320c0f800c30c334000d00c340031000c0f030003c43032
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 10470277217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd00c8ccd03c40cd0f37f3033c3c3000c0c303cc3cf0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c30f003f00fcc3c33e3cf803e0cc8f3230f80c3
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 10662277217
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c4ccd3f37f3000c3c300cc3cf0
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033c0c33cc8c3e3cfb00f
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 11046277217
noncomputable def c243tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c3f0f00f3c330f0000c0f0300c3c0f0f0
noncomputable def c243tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc37330d3cc37300dff3c33031003c4330d
noncomputable def c243tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c243tlll c243tllr
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccccbc3320ccc80332cc0c8f03230ccbf3cdccf34f3cdf0f3730cd00f34c3cd0cf343032
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c243tll c243tlr
noncomputable def c243trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8333ecccf8c33efccc8303e00cfbc33e
noncomputable def c243trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cfccf30f3cc0cf3300ccc0f3f03ccccf3
noncomputable def c243trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c243trll c243trlr
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33f3ccf3f33fcccfc333ccccf0f33f30cff033c30cfc033ffcf33003c00cf3033c0ccf
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c243t⟩
theorem c243tlll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlll.values = true := by
  decide +kernel
theorem c243tllr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tllr.values = true := by
  decide +kernel
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c243tlll c243tllr (by decide +kernel) c243tlll_closed c243tllr_closed
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trll.values = true := by
  decide +kernel
theorem c243trlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trlr.values = true := by
  decide +kernel
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c243trll c243trlr (by decide +kernel) c243trll_closed c243trlr_closed
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 11110277217
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccd3f37cf000c3c30fcc00f1
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033c0f33cc8c3e3cfb00f
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 11430277217
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ccd3f34c32f3c3ff000c3c30fcc00f1
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f30f033f0cf03cc3f30fc8c3e3cfb00f
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 11686277217
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cfcc0cc030c0cf0330cb0f1333703100c3c3003c4c3e
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 12068197217
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c00300f8c3e300c0cd3337c3000c0c3003c4002
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 12070117217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f30f83f200f800300c80cd3337c3000c0c3003c40f2
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 12326277217
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f313fcc433310f0c4fc313ccc4ff300c0c4fc30000c0f0303ccc0f031
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f23f3cbff32fccc8ff323c3c8fc32ff0c8f0320c3343ccdfc0c8f332
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3303c3c330c0cc0c333003c303e0f0f8fff23cfcbf3f2fffc80033
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf3ff3c33cf0f33cfccf3cf3c3f0f0c33c0f0f30c3c330f33c3cf0cf
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 783) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 783) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
