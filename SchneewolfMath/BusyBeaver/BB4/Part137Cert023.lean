import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1767M : Machine 4 := unpackMachine4 805331297
noncomputable def c1767tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c03030fc0c30330
noncomputable def c1767tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc0cf30fccc00f30c3cc3cf30
noncomputable def c1767tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c1767tllll c1767tlllr
noncomputable def c1767tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03f3c3fcf00cfc03cf0cc3c0f0f0fc3c33cf0
noncomputable def c1767tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0c030330c0c33030c00cfffc0000cc0033c00c
noncomputable def c1767tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1767tllrl c1767tllrr
noncomputable def c1767tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c1767tlll c1767tllr
noncomputable def c1767tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c3cc33f30c03c30330cc0c30c30cf0c33330c
noncomputable def c1767tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10c00400c1c0304ff0cf3c303f0ccfc33ff0c
noncomputable def c1767tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1767tlrll c1767tlrlr
noncomputable def c1767tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc13f307fcc10cf043cc1c3304ccc1f33073cc1
noncomputable def c1767tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400cdc03343f0dcc034330dccc373f0d
noncomputable def c1767tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1767tlrrl c1767tlrrr
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1767tlrl c1767tlrr
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c1767tll c1767tlr
noncomputable def c1767trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccdf33343ccdcf3370ccd3c337f0cd03334cccd
noncomputable def c1767trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcdccf34f3cdfcf37c3cd00f3703cd30f3433cd
noncomputable def c1767trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1767trlll c1767trllr
noncomputable def c1767trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332c0cc8c332f0ccbffcd0ff373fcd3ff340332
noncomputable def c1767trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2fc3c83cf2cf3cb30f23cccbf3320c3c8f0f2
noncomputable def c1767trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1767trlrl c1767trlrr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1767trll c1767trlr
noncomputable def c1767trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ec0cf8c33ef0cfbf03e000fb003e3c0f8033e
noncomputable def c1767trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ffcf80033c00cf0f3e3ccfbf33e03cf8ff3e
noncomputable def c1767trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c1767trrll c1767trrlr
noncomputable def c1767trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3f03cc0cf3c33cf00f303ccf0f33003ccc0f3
noncomputable def c1767trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcf0ff333fcfc3f300fcf03f330fcc0ff3
noncomputable def c1767trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1767trrrl c1767trrrr
noncomputable def c1767trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1767trrl c1767trrr
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1767t⟩
theorem c1767tllll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllll.values = true := by
  decide +kernel
theorem c1767tlllr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlllr.values = true := by
  decide +kernel
theorem c1767tlll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c1767tllll c1767tlllr (by decide +kernel) c1767tllll_closed c1767tlllr_closed
theorem c1767tllrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllrl.values = true := by
  decide +kernel
theorem c1767tllrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllrr.values = true := by
  decide +kernel
theorem c1767tllr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1767tllrl c1767tllrr (by decide +kernel) c1767tllrl_closed c1767tllrr_closed
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c1767tlll c1767tllr (by decide +kernel) c1767tlll_closed c1767tllr_closed
theorem c1767tlrll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrll.values = true := by
  decide +kernel
theorem c1767tlrlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrlr.values = true := by
  decide +kernel
theorem c1767tlrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1767tlrll c1767tlrlr (by decide +kernel) c1767tlrll_closed c1767tlrlr_closed
theorem c1767tlrrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrrl.values = true := by
  decide +kernel
theorem c1767tlrrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrrr.values = true := by
  decide +kernel
theorem c1767tlrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1767tlrrl c1767tlrrr (by decide +kernel) c1767tlrrl_closed c1767tlrrr_closed
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1767tlrl c1767tlrr (by decide +kernel) c1767tlrl_closed c1767tlrr_closed
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trlll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlll.values = true := by
  decide +kernel
theorem c1767trllr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trllr.values = true := by
  decide +kernel
theorem c1767trll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1767trlll c1767trllr (by decide +kernel) c1767trlll_closed c1767trllr_closed
theorem c1767trlrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlrl.values = true := by
  decide +kernel
theorem c1767trlrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlrr.values = true := by
  decide +kernel
theorem c1767trlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1767trlrl c1767trlrr (by decide +kernel) c1767trlrl_closed c1767trlrr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1767trll c1767trlr (by decide +kernel) c1767trll_closed c1767trlr_closed
theorem c1767trrll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrll.values = true := by
  decide +kernel
theorem c1767trrlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrlr.values = true := by
  decide +kernel
theorem c1767trrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c1767trrll c1767trrlr (by decide +kernel) c1767trrll_closed c1767trrlr_closed
theorem c1767trrrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrrl.values = true := by
  decide +kernel
theorem c1767trrrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrrr.values = true := by
  decide +kernel
theorem c1767trrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1767trrrl c1767trrrr (by decide +kernel) c1767trrrl_closed c1767trrrr_closed
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1767trrl c1767trrr (by decide +kernel) c1767trrl_closed c1767trrr_closed
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 869331297
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c1c304ccdcc30f0c00c3c300c33f0c
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fbc3e03cccf2ccc8f32fccbcf2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 1061331297
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103307fff00cc303f0c0cfc3f3f0000c3f03003cc03ff0
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fccff3e303ccccf30c3c83cf203f34ffcd00cc8f03e
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 1125331297
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c10ff0400c10cc303f0c03307f3f00ffc00f30000c3f0300cfc3fff0
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff33fcf8c0f3333cc3cf23c0f8033203f34ffcd0c3c80f3e
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 1189331297
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c13337ccd0c30f0c00c3c30f033f0c
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfcfec0cc0f3ffcbc3ef3c83f23fc8cfe
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 1317331397
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c00307f3f0fffc0330c03cc3f0f0000c3f03000cc3fcf0
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cf03e3ccf8ff3e00cc830f23c334f3cd3ff343cf2
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 2597331397
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c8fc32fc33400c13c3340c3230c07f30c00c04330c000c3f0303cc33c301
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3c0fbf03e0f03c30f23c3c8f33200cc83332fcccbf0f2
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 3877331397
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00cc830f23c0f800c1000c3f0300cc30f0cd
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 7717331397
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3e0303cf03e3f0f8f33e00cc830f23f334f3cd3ff343cf2
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 8997331397
noncomputable def c1776tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x320100012850805f95c29283c6e5601da0f1f95807683c000f0a4a0d0003807683400000000600ed480001805bd20000601b95c29283c
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcade0001238000006438200010a10e08076800048ecadf2852594076da1496501da000ec972b78003b2501db28525972b7da14965
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94454273) c1776tll c1776tlr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f95da147ca01db4943349b95ca147ca7e572851f29b95da147ca5bf30a49708edc80765c2000f2851a48003da146923b730a497096fc80765c2
noncomputable def c1776trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bf23b428bcedcd250a2f5bf349428bcedc8ed0a2f7e56000df680005250a1f01da3b4334b2b78ed0cd26e56000df680000ed0a1f
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485318057170) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538066) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xed685250a42921da149400018000), (unpackWindows 8 3 5 0x5bf276e72b780ed7e56dcac0038000), c1776t⟩
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tll.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlr.values = true := by
  decide +kernel
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94454273) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trl.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trr.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485318057170) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538066) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 14117331397
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3e030fc3cf23c0f8f33e3ff3403323c3340ccd3cf3430f2
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 15397331397
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33010fc04330cfcfc3fff00fc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3e030fc0c3e0f3c8f03e3ccf8ffcd00cc80ccd03304f0cd3cf3430f2
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 16677331397
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8f0cdfc33403323cc33f30c000c3f0300cc3000c1
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3ffc3c8f03efccc830f23c3cbf03e
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 20517331397
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc3f00c033c3fcf0fcfc3ff30003c3fc30000c3f030fccc3f0f0
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffcc003043cccff333f3ccffc3030cc0cc33f30c0fc33f0cc
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261132) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f8fc3e0f3c833f20ffc8033203cc8f3cd3c334fccd3ff3430f2
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc0c3f3f0fc033f3cff8fffe3fcf8f0fe3f3f8f03f
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261132) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 21797331397
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3e030fcf03e3f0f8f33e00cc830f23f334f3cd3ff343cf2
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 165331497
noncomputable def c1782tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3fc3000cc0f330fc0c03c30000c030303c0c0fc30
noncomputable def c1782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3034c00df0034cc0d0fcf000c1ff3c0033c0ccf00cc1
noncomputable def c1782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1782tll c1782tlr
noncomputable def c1782trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc83ccd3f334f3cd0c334f0cdf0c3400cdf0337cccd
noncomputable def c1782trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c33c30c3cc33f30cf33e0f3c8f03e3f0f830c3
noncomputable def c1782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1782trl c1782trr
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1782t⟩
theorem c1782tll_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tll.values = true := by
  decide +kernel
theorem c1782tlr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tlr.values = true := by
  decide +kernel
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1782tll c1782tlr (by decide +kernel) c1782tll_closed c1782tlr_closed
theorem c1782trl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trl.values = true := by
  decide +kernel
theorem c1782trr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trr.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1782trl c1782trr (by decide +kernel) c1782trl_closed c1782trr_closed
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 229331497
noncomputable def c1783tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf700078dd001e2d1cf1b9b80000700078bc400007c6e78bc4000009e36e1806ae8d0000058c000000000018001e2d000001803de8d00000180000001e36eb9c
noncomputable def c1783tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x700f1b75d01ef400003c35002f400073c35000f19e373c3500000c6dc320105e8d000039e03de8d00e785ec0000000003201000f100003c35
noncomputable def c1783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 98799422928) c1783tll c1783tlr
noncomputable def c1783trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf19e36e68e00000db864382000f10000068e01ef40000068e6ad0700000382a35680000038239ce70000038241ce7000003825a0e7000003820000000064382
noncomputable def c1783trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf79e373a630001700f1ba3b000f700003a63bd1ab00073a63002f4000786ee00007c6dc3892a3574000036ce01ef41cf1b6ce5d1ab00000403
noncomputable def c1783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064785554) c1783trl c1783trr
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 485603165) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x1cf1b00f1b00e78000789e373000739e36ec6dc30000300000), (unpackWindows 17 4 5 0xf70001701ef4002f4a3574000f13de8d6ae8dbd1ab5d1aba35686ad075a0e741ce739ce70000700000), c1783t⟩
theorem c1783tll_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tll.values = true := by
  decide +kernel
theorem c1783tlr_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tlr.values = true := by
  decide +kernel
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 98799422928) c1783tll c1783tlr (by decide +kernel) c1783tll_closed c1783tlr_closed
theorem c1783trl_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783trl.values = true := by
  decide +kernel
theorem c1783trr_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783trr.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064785554) c1783trl c1783trr (by decide +kernel) c1783trl_closed c1783trr_closed
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 485603165) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 421331497
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ccf2f334332f0fbf3c030433c00c3c303cf0ccd
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 485331497
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc340c0d0cc343f3c030f0333c00307f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0cfcc33cf0c3f033fcf833033c30cfc3e0f3c8f03e00cc8fccd3cf34ffcd0c3c8f33e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 549331497
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc0f0f0000c3f03003cc0fcf0
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400c1033040f3c3ffc3fff00ccf03f3c
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf83cf23c0f8033203f343fcd3ff3430f2
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cf3c30ff0cfcc30fcf8ff3e3c30c33c3
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 741331497
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf333cbccd0ccbc3e0304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 805331497
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13cf3f3cf007c3c00c3c3030f033c
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0fbc3333cccf23337ccd0cc8c3e
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 869331497
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cccf2f334332f0fbf3c030433c00c3c303cf0ccd
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 1125331497
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd03f340cc10fcf000c13c337fff00ccf00f30000c3f030fcfc00f3c
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccfff33f3cc33f33cfccf03e3fcf830f23ff3403320f3c8f0f3
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 2597331597
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c00307fff0ff3c3f3f00ccf3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3e0333cfc3e0f3c8f03e3ccf8ffcd00cc8fccd03c34f0cd3cf3430f2
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 3877331597
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf000c1fffc3f3f00ffc0333cff3c3f0f00f3c00f30000c3f0300c3c033f0
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcf80ccf3ccf8f03e00cf80f3e0c3c8ffcd00cc8f3cd3c33403cd03f343cf2
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 7717331597
noncomputable def c1793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307fff00ccf03f3cfc3c3fcf0000c3f03000cc3f3f0
noncomputable def c1793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cf03e3ccf8ff3e00cc830f23c334f3cd3ff343cf2
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1793t⟩
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  decide +kernel
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 8997331597
noncomputable def c1794tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e56f7bdf61b9580037d86e5601bdf61b958def7d8000e01da2d0003d1f68b400000000600ed4800018000011a48600ed4da347c8
noncomputable def c1794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76c68fb25000168d08040005a3491d01da000ec9400000032016e571a3df600768df68e401daf7da3900005243201
noncomputable def c1794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895642888152) c1794tll c1794tlr
noncomputable def c1794trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf490da48076800048e01db1a49238003800369200000190e0800048643823b7237becb4edcbdefb2d3b7347becb40004684382
noncomputable def c1794trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bed1a3701dafb473480000ed1a1f0000fb4687cedcd1f65c63b7201d9718edc8df65c63b72f7d97180768ed1cd2
noncomputable def c1794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034110610) c1794trl c1794trr
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021263149869) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa3ecf7d86fb0076b4691a49f688ed18d1f47bdef78def00df490c0018000), (unpackWindows 4 3 5 0x3b7203b40038000), c1794t⟩
theorem c1794tll_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tll.values = true := by
  decide +kernel
theorem c1794tlr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tlr.values = true := by
  decide +kernel
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895642888152) c1794tll c1794tlr (by decide +kernel) c1794tll_closed c1794tlr_closed
theorem c1794trl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trl.values = true := by
  decide +kernel
theorem c1794trr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trr.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034110610) c1794trl c1794trr (by decide +kernel) c1794trl_closed c1794trr_closed
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021263149869) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 10277331597
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1fffc0333c0fcf3fcf0000c3f030fc3c3f3f0
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3c0f8f33e3fcf830f23cf34ffcd00cc83cf2
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 14117331597
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cc830f23c0f800c1000c3f0300ccf0f0cd
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 20517331597
noncomputable def c1797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf00ff0fffc3f03cff3c003f0000c3f030fc3c3f3f0
noncomputable def c1797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f043ffcffff000c1ff3f033fc0fcf3ff3cfc3f3f3fc
noncomputable def c1797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1797tll c1797tlr
noncomputable def c1797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf833f20ffc8f03e03cc830f23cf34ffcd00cc83cf2
noncomputable def c1797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcfcff3cffc0fff3fff8f0ff3c3f8fcfe3cff80cff
noncomputable def c1797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1797trl c1797trr
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1797t⟩
theorem c1797tll_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tll.values = true := by
  decide +kernel
theorem c1797tlr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tlr.values = true := by
  decide +kernel
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1797tll c1797tlr (by decide +kernel) c1797tll_closed c1797tlr_closed
theorem c1797trl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trl.values = true := by
  decide +kernel
theorem c1797trr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trr.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1797trl c1797trr (by decide +kernel) c1797trl_closed c1797trr_closed
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 23077331597
noncomputable def c1798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fcf0f03c0ccf0f33cff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf34fffc00304f0cd0cff0f3fc3c3f03cfc3f3f03ffc
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1798tll c1798tlr
noncomputable def c1798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f8f33e3fcf830fe00fc80ff200cc830f20f3c8f03e
noncomputable def c1798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff0c3fc0cff0cff80ffe0fff83cff
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1798t⟩
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tll.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlr.values = true := by
  decide +kernel
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trl.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trr.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 37339217
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b9ce72d000f0739cb56d6800382500003839c7407580038256b5a000e09400039ce20100010738805ad4800018000000000600eb480001800000000c80400039ce71d
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5a3839cd5ad68e0e7356b5b0739cd40758e0e7353ada3839cd4075c1ce7353adb0739cd56d6b9ce73501d6e739cd4eb6b9ce7356b5ae739cd56d6c1ce735
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939984685) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d6b9ce6ba6b5ae739ae8075b9ce6ba000ee739648003c1ce5923adae739ae8075800048e6b5a000123800000643825b5a01c1cd5ad680707350000e710e080038003592
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5a000db09ad680036c23ada01c1ae96d680706ba6b5a01c1ae8eb68e0e6ba5b5a3839ae9ad6c1ce6ba3adb0739ae96d6c1ce6ba01d63839ae9ad68e0e6ba
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31610169018) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011062605621) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x380e0e839ce7380018000), (unpackWindows 6 3 5 0x1ad6adad3ada03ac0038000), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939984685) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31610169018) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011062605621) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 2597347297
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e09e73800038201de000ecb40038071b55000038c6d5400a80718d85a180000804f35800344400000000600ef5800018001ea000e3600000003201
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4000060f9ad000132c80038076abe01e601c571968c8000792000e000de480004636382465e0000e08000006438201de00016380000e36a9e
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501337871234) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb464079a32f01de79ae6b465e779ce739c0038000), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501337871234) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 3877347297
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038261ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d1100000003201
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad0000183c0038076abe01e601c57180038e319da01de000163800380037925a180000e080000064382000118d8e080000e36a9e
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1151990760322) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a1879ae6b4218761ce739c0038000), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1151990760322) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 7717347297
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b80039e03d56000d130f55818f44c3d56c63d130f55818c7a000000000600f1580001803d560031e80f55b18c7a0
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01cf17407a818fc2d01eac63f0b4000000320101eec63e78000b80739e0002ec7ce7800788003c2d
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33153415648) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38078bc6000e000e2480000e78b9e0000f9e2e780004e78382000039cf1740003e73c5d00000190e08078800058e
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad0c6318feab4000c63faad006318fc003be73ae201eac7cd738003b1f8bd6000e39ceb8aab4000060f
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883815886) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 991902813) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9cc739b1f300e6c63c0c7b18c031800300018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33153415648) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883815886) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 991902813) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 8997347297
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f20646ba0f7581914543dd6c64515007c8003ae83dfa06322e0f7eb18c8b800000000600f3580001803dfa00322e0f758003454
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ad75940798003d2d000e01d7594003b235d653dd60031c84f75818c721003201d6ba000cb235ae80000000c804f75b18c721
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33472191208) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eec63bab80000ebac9e00011aeb27807b818eeae00015ae8e08079800058e01ee06475d407bb191d7500000190e080038003992
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb4318c647bad0000183eeb4000c647bad0063191c0038eb5bea01ee01d575807bb2355d6000ec8eb378003c6b5bea
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940027086) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74145125) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11ad475ab23500eac6440c8b18c031800300018000), (unpackWindows 5 3 5 0xf701e67bac0038000), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33472191208) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940027086) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74145125) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 10277347297
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd9ce0000e09fb38000382000e01cf1740000e73c5d39ce0000e0800b80739e00000000c804f55800344c00000000600f15800018001ee000e7800788003c2d
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e73ae2aad0000183eab78000db2000e01e2f1807a80735ce000e000e2480000e78b9e00000190e080004e7838201e20001638f55800c7a2
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579876877186) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x16fd80f501e355bcf55bf67d9ce739c0038000), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579876877186) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 15397347297
noncomputable def c1805tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x3b9620d0b76e983eb61c56ede2a21fad8715bb78a887eb61a16ede2a200078685bb78a883eb61a16ede2a200078715bb78a885b1cf80000dd211fba2a000001a10001cc80000d09216c72e00000060000000000000180038f120000006003ee8a80000068403b97e000037484
noncomputable def c1805tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x16c73e85bb775143ee99b76f157bc1fba66ddbc55ef03ee998006857bc239f3addbc56ed072fceb76f15bb41fba66001a15ef072fce800685bb4000022001a16ea88e7ce800685bb40fad860000342a00ee58b78addba616c762de2b76e987eb6180000d0a8000022ddbc56ed0
noncomputable def c1805tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 102586774835392152) c1805tlll c1805tllr
noncomputable def c1805tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x3b97e0d0b74c750000380068551956c73e0d0b74c753eb6380000d417639f740000d485572fdd0000352155fad8e00003505d000000342dcd11400000000030801001c780000c9094fba160000008015b1cfc56eddd4503b97f15bb775147ee85800000200400000de2b73445
noncomputable def c1805tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x7eea0800685e374fba82ddbc578dd72fdd378abd2335cbf740d0af48cd8e7dd378abd2334fba82001a178dd7eb63c56edd13140077315bb744c53eb63c56edd1314fad8e85bb744c50ee5fb78add31d40077285bb744c57eb63a16edd131639f740d0af48cd
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 102584357070785653) c1805tlrl c1805tlrr
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16774047852885268) c1805tll c1805tlr
noncomputable def c1805trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0xfad8e000002e368e7dd000010a8b9cbf74000042a2e000000342a888780071e00000120e0000380000c784800000de2b4221e00000216e683809cbf5addbc5690d0000000061038080000eddbc5690d8e7d6800685a435cbf5a001a1690d8e7d6b76f15a4340000115b9a0e02
noncomputable def c1805trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x3b97e0d0b43ab672fd6b78abe3a496c73e0d0b43ab672fd68342be3a49cbf5a0000d8e928e7d68342be3a4a39f5ade2af8e927eb63c56e9989f9fad8e85ba6627e3eb63c56e9989f80000ede2b7726a00003800648c8f80000e0d0b7726a3eb63a16e9989fa39f5a0000d8e92
noncomputable def c1805trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 142664794799877686) c1805trll c1805trlr
noncomputable def c1805trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x77285ba662fe5b1cfc55e916ba83b97f157a45aea5b1cfa15e916ba96c73e006a45aea0ee5f801a916ba83b97e857a45aea001dcb76f15fb79fad8eddbc53ebe001dc800685fb79fad8e001a13ebe0ee5fb78ad0ead8fad8e001a13ebe3eb63b76f14faf80000eddba286e6
noncomputable def c1805trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x8e7dd378ade0b7dcbf74de2b782df8e7dd0342de0b7e39f7400000160f72fdd000000583dcbf740d0b782df8e7d68006a21c7a39f5addba2871e72fd6b76e8a1c7a39f74de2bc67068e7dd0342f19c19cbf740d0bc670672fdd378af19c19cbf5a001a8871e
noncomputable def c1805trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 131053874733822) c1805trrl c1805trrr
noncomputable def c1805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 102584357070584502) c1805trl c1805trr
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 142892728106449117) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 7 0x376f15bc56f15bb742ddb8342ddbc55e0d0af000d08000340000600000), (unpackWindows 12 3 7 0x7eb639f5b1c3b97ee5fba8e7dd000ee5cbf5b1cfad5b1cf800e3c0000e00000), c1805t⟩
theorem c1805tlll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlll.values = true := by
  decide +kernel
theorem c1805tllr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tllr.values = true := by
  decide +kernel
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 102586774835392152) c1805tlll c1805tllr (by decide +kernel) c1805tlll_closed c1805tllr_closed
theorem c1805tlrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrl.values = true := by
  decide +kernel
theorem c1805tlrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrr.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 102584357070785653) c1805tlrl c1805tlrr (by decide +kernel) c1805tlrl_closed c1805tlrr_closed
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16774047852885268) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805trll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trll.values = true := by
  decide +kernel
theorem c1805trlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trlr.values = true := by
  decide +kernel
theorem c1805trl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 142664794799877686) c1805trll c1805trlr (by decide +kernel) c1805trll_closed c1805trlr_closed
theorem c1805trrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrl.values = true := by
  decide +kernel
theorem c1805trrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrr.values = true := by
  decide +kernel
theorem c1805trr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 131053874733822) c1805trrl c1805trrr (by decide +kernel) c1805trrl_closed c1805trrr_closed
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 102584357070584502) c1805trl c1805trr (by decide +kernel) c1805trl_closed c1805trr_closed
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 142892728106449117) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
