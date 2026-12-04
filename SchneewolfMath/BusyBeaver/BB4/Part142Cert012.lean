import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c645M : Machine 4 := unpackMachine4 751907277
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03200cc800c10c33730cdfc030330c000c0f0303c030f0cc
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfccf0f3fc3cc0cf3cc0cc30f3f00f8033ef0cfb30f3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 751931277
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd3c33000c10c3f7f00c000c0f0303c030330c
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3fc3cc0cf30cfcf303300cc8c0f2f00f8f0f3
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 751939277
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f400c13c0f7f03d0cc30f0cc000c0f030fc0c3f001
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfcf3033fc0cc0cf3f00f8f03efc3f40332303cbf03e
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 751947277
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f430fdcc3f4f0fd0cc30f0cc000c0f030fc0c000c1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3fc0cc0cf30cfcff03e303cbc03e3c0fb3033
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 758251277
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc303f0c3cfc0cff03ffc0ccf03f3c0f0f0000c0c0f0033c0c3f0
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0433cd0030403c10cf04f3cc33f30fccc3c330cccc30f30ffcc
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfb0f3ef00fb033ef0cf8c3f233fc8c0f200cc80f32333cb003e
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcf0ffef3ff80cf3f33fb03fec03fbc0fec33fbc3fe
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 758259277
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ccfc330f30c0cc33330cfcc33300c3c033f0f0000c0f0f00c033f00c
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00c800323cf37f3cdc00cbc0cd0cf37000d0030700c13033733cd
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f33c3cfc0f3c03ccc0f30c3cfc0f2f00fbc332c0cc8c332303c800f3
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3ff3cc33f3ccfcc3cf3cf3ccccf3033cf0cf3f33ccfcf3
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 758267277
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343c10f37fccfc33ccc0307c0cffc0c0c0fc003033c3cf03fc0f0c
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f30ffb3fe33cc0fec0fb33ec3cb0320ccb332cfcb0fe
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 758291277
noncomputable def c652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffc0c0cf033cf000c033033c0ff0
noncomputable def c652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340c10f34fccfc30cccf333fcc
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c652tll c652tlr
noncomputable def c652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f83f2cfc80f2c0c8332cccb0f2
noncomputable def c652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3c3fb3fe03cfcf3
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tll.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tlr.values = true := by
  decide +kernel
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trl.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trr.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 758299277
noncomputable def c653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30ff000c0cf0f3c3ff0
noncomputable def c653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340c1ff300010c0400d
noncomputable def c653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c653tll c653tlr
noncomputable def c653trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f20ccb332c3c80320f34fcdff37032
noncomputable def c653trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3ccfb0fecff8cf3
noncomputable def c653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c653trl c653trr
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653tll_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tll.values = true := by
  decide +kernel
theorem c653tlr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tlr.values = true := by
  decide +kernel
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c653tll c653tlr (by decide +kernel) c653tll_closed c653tlr_closed
theorem c653trl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trl.values = true := by
  decide +kernel
theorem c653trr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trr.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c653trl c653trr (by decide +kernel) c653trl_closed c653trr_closed
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 758307277
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf033cf000c00f033c0ff0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343c10f37fcc0330cccf3300c1
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb0f2c0c8332cccb3f2
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfb0fecff8cf3
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 758331277
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd3333ccc0307c0c3c33cf000c0cf03033f0c
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3c3cb03ec0c8332cccb33e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 758339277
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0330c0cf030f0cf3c0ff000c00f033c3ff0
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f43c1ff07c3dfc040c1f333fccf007cc1
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fb0f2cfc803ec0c83320ff4ffdfff7332
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3fcfb0fe0cfb33e3cfb3fe
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 758347277
noncomputable def c657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0303f000c0cf0f3c0ff0
noncomputable def c657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f043fd3ff7fccf3303cc3f300c1
noncomputable def c657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c657tll c657tlr
noncomputable def c657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfeccf80fec3fb3f20ccb332c3cb03e
noncomputable def c657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfffe0ffb3fe3ff80f3
noncomputable def c657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c657trl c657trr
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tll_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tll.values = true := by
  decide +kernel
theorem c657tlr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tlr.values = true := by
  decide +kernel
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c657tll c657tlr (by decide +kernel) c657tll_closed c657tlr_closed
theorem c657trl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trl.values = true := by
  decide +kernel
theorem c657trr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trr.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c657trl c657trr (by decide +kernel) c657trl_closed c657trr_closed
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 758371277
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033ff030303f000c0cf0f3c0ff0
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f04fccfc33ccc0f33fcc
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb3f2c0fb332fff70320ccb0f2
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3c3f83fecff8cf3
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 758379277
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0f043fdff33f0cf3300c1f033ff03033cf000c0cf03fc0f0c
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe03cfcf3ccfb3f2c0fb332c0c8332c3cb0fe
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 758387277
noncomputable def c660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c0fc0ff000c0cf0f3c3ff0
noncomputable def c660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f043fd3ff7fccf3303cc3f300c1
noncomputable def c660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c660tll c660tlr
noncomputable def c660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0fb33e03f83f20ccb332c3cb3f2
noncomputable def c660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3cff8ffefff8cf3
noncomputable def c660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c660trl c660trr
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tll_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tll.values = true := by
  decide +kernel
theorem c660tlr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tlr.values = true := by
  decide +kernel
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c660tll c660tlr (by decide +kernel) c660tll_closed c660tlr_closed
theorem c660trl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660trl.values = true := by
  decide +kernel
theorem c660trr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660trr.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c660trl c660trr (by decide +kernel) c660trl_closed c660trr_closed
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 761451277
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3040ccd0330430c13c3043cc13f330f0cc0f330330c000c0030c0c33000c1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30cfcc333e30cfbc33e033ccc03ef00f80cf2003c8c0f2333c8033e
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 761459277
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf30cfcfc03e00cc8c0f20ccf8f0c100c34f0cc000c0330c003040ccd
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 761467277
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0c80cd3307cc13337f0cf333c0c00c0c0c3c300c1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcf80f3f3cc33eccf803ecccb0f2c0f8f3e
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 761491277
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd3307ccc0307cc1fc3030c3c30c0c00c0330f030ccc
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cff3e03cfcf3ccfb03e0cf80f20ccb332c3c8f3e
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 761499277
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc07ccc0004f0c00c0c0cf033f0c
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d3307cc10037c0d
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb332c3cb0323337ccd00c8332
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3ccf8f3efcf8cf3
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 761507277
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0c80cd3307cc13337f0cf333c0c00c0c0c3c300c1
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf33e3cfb03ecccb0f20cfbf3e
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 761515277
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3040ccd3f33000c13c3043ff00cc303cf0000c030f00cfc0f0cc
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30cfcc333e00ccc0f33333cbc03e03f340332303cbc33e
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 761531277
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdc0c80fd3307cc133f7f0cf333c0c00c0c0c3c300c1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf33e3cfb03ecccb0f20cfbf3e
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 761539277
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07cccf004f0c00c0c0cf033f0c
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f7c3d3307cc130f4f3d
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c669tll c669tlr
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33cfbf3e33cc33e30fbc3ec3cb0320ccb332c0fb33e
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 761547277
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c833233f7cc103f7cfd0307f0cf333c0c00c0c0c3c30cc1
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcf80f3f3cc33eccf8c3ec3cb03ef0f8f3e
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 761571277
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc33ccc0f33c0c00c03f03030f0c
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdff040fd33f43c10304cc1f304fc1
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cfb33e3cfb3f20ccb332c3cb03e
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3c3f83fecff8cf3
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 761579277
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f333fcc0304f0c00c0c0cf033f0c
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fd0f04fc1ff04cfd
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cfb0f2c0c8332cccb3f2
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfb0fecff8cf3
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 761587277
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdff040fdf3043c13f04cfd
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3e0fcb3f20ccb332c3cb03e
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fff80f30ffb3fe3ff8cf3
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 761595277
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf304fcc10c304f0c1033043ccc3f33030cc000c0330c3c33000c1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc33f3f0cf8333e033cfc03e00cf8ccf200cc8c0f2300f8c33e
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 8444643277
noncomputable def c675tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c0330303030c
noncomputable def c675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c8332ff300c1c0cb332
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c675tll c675tlr
noncomputable def c675trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb33ec3fbff20fcb3f23fcb03e
noncomputable def c675trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333cfcf30fcfff3
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tll.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tlr.values = true := by
  decide +kernel
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trl.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trr.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 21244643277
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc30cccf333c0c00c03f03030f0c
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2cccb0f233cb032ff300c10f04332
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe03fb0fe0ffb03ecfc8ff2ffcb33e
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 707051297
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033700cd3033700c1fcc3000c100337330ccc030330c0003000300c0c33030c0030f30c
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cfc332c0cc8c332000cc0cf3
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 707059297
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00cbc0cd000cb000d0030700c130337f30cccc30f30ccc0300030cc0c0300c0cc300001
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cfccf3c33ccccf30f3cfc0f3c03ccc0f3300cf033230ccbc332003cc0cf3
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 710267297
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc8c0cd0030700c1f0337330c3cc33300c000c330300cc33f30c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cc3cf3333cfccf3cf3cfc0f3033ccc033f0ccb000e303cf0cf3
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 713467297
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc80032c00c8c0cd0030700c1f0337f30cccc30f30ccc0300030cc0c0300c0cc300001
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cfccf3c33ccccf30f3cfc0f3c03ccc0f3300ccc332f0ccb000e003cc0cf3
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 716667297
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332000c803323033400c1c0307c0cd3cc30330cccc30300c000c33030cc033f30c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03cf00f3303ccc033f0ccb000e003cc0cf3
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 719867297
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccbc0cd00ccb00cdc030400cd30337f30cccc30f30ccc03000300c0c330300cc3000c1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cf000ef0cc8000e000cc0cf3
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 726267297
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c33c3030cc33330030c0cc30000c0c030cc0c03c30
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc10c30730c10f307330ccc0333c0c0cc3000c1
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ec00380c0ec3038033230334cccd30f34000e
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf330cccc0f3033ccc03330c3b00cec3338cc33
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 732667297
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c800c130337c0cd3c033f00c000c33030cc030330c
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf30f33c3cff0f3f00ccc0f300ccb000e300cc30f3
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 735867297
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc0332c0038c0330cc3000c1000c33030cc030c0cd
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 742267297
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33230337c0cd0033400c1c030700cd3cc30330cccc333030000c03030cc033f30c
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cc003e30ccbc332c00f80cf3
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 745467297
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323033400c1c0307c0cdfcc33330c3cc33300c000c330300cc303001
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf30f3ccccf3f33cf3cf3033ccc0f3f03cf003ef0cc8003e300cf0cf3
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 751867297
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccb30cd00ccbc0cdc0304c0cd0c337f30cccc30f30ccc0300030cc0c0f0300cc3000c1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cfccf3c33ccccf30f3cfc0f3cc0ccc0f3300cfc332c00f8c03e0c0cc0cf3
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 767867297
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc0332c00f8c0330cc3000c1000c33030cc030c0cd
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1987075297
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3043c1cf043cc3f300cc3c33f0c33300c1
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf30ccf33303cff3200cf332cf343323ccb033
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc33cccff33c30fcc3c00f0fcf3f3c03c0cf
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 4547075297
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332000c803323033400c1c0307c0cd3cc30330cccc30300c000c33030cc033f30c
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f3f3cffcf30f3ccccf3f33cf3cf3033ccc0f3f03cc00f3f0cc8c033c03cf0cf3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 10947075297
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c800c130337c0cd3c033f00c000c33030cc030330c
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003cf0f3fc3cc0cf3303cc30f300cc8c033f00cf30f3
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 707091297
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1cc030330cccc303330000c3303000cc33330
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033cc0332303340ccd33334c033
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 716699297
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3043301ccc04330c000c33030cc033330c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033cccc0e00ccb033203038c033
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 726299297
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ab3a8ea2e0004f064b1c0012dd12c726ac807a8b84da60001431369e9dc50c000000006026a480001800001a7706000048064b1c
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1369ea3a729b4d4000f4940003b8dd254da601e9ca40003b832010013a771b61369bb8dae80000000c80400071ba201
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657702619320) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9b0f4ee4e0001c190e08000374438200015d3b89ad355751d650012dae9d66d350f51d65b4d51d475940000064382
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d35574ecf3026dc6ea64ed350f4ecf3b4d51d3b3cc09b0003993b4d4000120c0000c874830001a21d20c09b3b83993
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41682267726) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41726729549) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1a771b5d6a3ae37401eb8dad7518ea23d46ba7474e1e9cee35ba2706400c8ee0c0018000), (unpackWindows 5 3 5 0x1364da769a80048000), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657702619320) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41682267726) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41726729549) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 729499297
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c1e01d18a40985193a3d000166588040000003201000146588060f50003a254c1f3a32760004b2c481c4c1e3a32761307800050c00000000601ea4800018000120192071307b2cc9d8
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98519679302616659e4c000588748383d4000120c0000c874830260000de4c0004e8cb260000cb32c9800000643820012c9d1904004d1966410000cb10e080980e8cb3e
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40896117309) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5996a32cc9d003a5993a326cb327460e8c658801900018000), (unpackWindows 5 3 5 0x1304c1f07a80048000), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40896117309) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 735899297
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48f0cbe800138c12871348e1979e04d22cbe27800048064a1c000000006022a480001804d220001430004df04a1c
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcbe30969150003c250001865f09400032f820100133c32fa0097cf0cbe80000000c8040005f18201
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40683752424) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f0cd2600000190e080005f0438200018c10e08004de786510013865f0f409a32f3c4502697c4f114004e278651
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x138669f4c09a32f889302697c6224c000619a483a454000120c0000c874830001821d20c09a0003893
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41354841414) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325132121641) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x17c6197c6278bcf001e30cbdf1365e73c307866304be0801900018000), (unpackWindows 5 3 5 0x1344d2348a80048000), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40683752424) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41354841414) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325132121641) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 742299297
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d3601e1ec000dd9f67b0003787d9ec00048064a1c000000006022a480001804d220001430004bec4a1c
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d2201e18a400061f6201a454000f09400000032014d22fb3e7613488f0f9d84d233c3e76000059f6201
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3689383856) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfb10e080004f0fb6d00000190e080003ecfb6d026987cf114004e1f66510012f9e194409a0f0fb6d
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26987da24c09a0003893026967da24c0000c8748300013c3369809a0f0cdc6a454000120c0005887483
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65850790) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41433381957) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3e7800f187dacfb61f3b3e73c3c787becf7d8801900018000), (unpackWindows 5 3 5 0x1344d2348a80048000), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3689383856) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65850790) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41433381957) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 745499297
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf3330f80332030f8c033003043301ccc07300c000c330300cc30c0cd
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 751899297
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1327da368d0065f68da3401978e368d04c9f18da340197c6368d000120192470004da8491c00000000601ea480001804c9e00014313278e368d0
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x132c8071b3d003238c6cf400046d420193d4000ec953278076629065f68c6360197c6d18d8065e01c63601978e318d8065f18c63600000003201
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2583288625368) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a8438200016a332980004636a65000168da994000006438200131b51924004da36649003368c6cf409946d1b3d00331b46cf40990e36a65
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcc6367b3003368d9ecc00cc6d47b34cb201d9ecc00c8e367b30001421d20c099000379302643b332fa4f500004830000321d20c09946d4793
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74239142) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3429047101) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d1b46361c6c01da36a46d1b46318c47188071b50801900018000), (unpackWindows 7 3 5 0x996400c81324c9f27a80048000), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2583288625368) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74239142) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3429047101) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 761499297
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f47b32ca647d1f1b32991327b32ca647d1e3b32991f47c6318d84c9e3b32991327c6cca647d1e01c6360004b32491c7d1e000e361327800050c00000000601ea4800018000120192471f478e318d8
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7d1e38d9945327c636651001396659268fa4631b3d001366659253278e36651a3e838c6cf68fa0071b3d93e838c6cf53278076629000196648064f50003b2593e801c6cf64fa4631b3d
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24f5000048393e8ccb32fa8fa332ccbea3e91b332f809946cccbe93e91b332f8099332ccbe0000ccb329800000643820000cc90e09327e5996514c9f6665945f47d9996517d1f96659440990ecccbe
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93e99665ece8fa65997b393e96665ece4fa46367b3a3e918d9ece8fa59997b393e838d9ece4fa00767b3a3e801d9ecc09959997930001921d20c099000379302659665e4e8fa0e367b3
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13137027) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149570537041) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x19666cccc6361c6c01da3188e3100e2ccb23660ecc664801900018000), (unpackWindows 8 3 5 0xa3e927d00993e8f4c9f27a80048000), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13137027) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149570537041) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1987107297
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3043c1cf043cc3f300cc3c33f0c33300c1
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c702tll c702tlr
noncomputable def c702trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf30ccf33303cff3200cf332cf343323ccb033
noncomputable def c702trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc33cccff33c30fcc3c00f0fcf3f3c03c0cf
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702trl.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702trr.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 3267107297
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cd0f0400d0c040c1c30700d
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303ccf32fccb033f0c833200cb03230cb332
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f0cf333fccfc03f30f33cfcf3cfcc0cf
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
