import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def c65M : Machine 4 := unpackMachine4 16064693077
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33ccf0f0033c030f0303ccc0f03c3cfccc333303ccc00330000c330300ccc0003c
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30d3c034330dcf3c730f1033c4300dfc0c730313c0c4f33c0ccf3333cfccf000f1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c20c30b30c20cc0830023c008f3023f3343ccdcf334cccdf03340ccdf3337fccd
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cffc33f300fcccf3f33cfc03f303ccc033f00ccfcc20f30b3cc2ff30bc0f3
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 17344693077
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0003ccc0f00c3c0ccc33330000c3303000cc0f330
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33334c0cdf03340ccd033c4300df0cf3333c003c4330d
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30830c2cc308f0c2cc008f0020f3373ccd0c0083302
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f300ffc03f30cfcc0f33f308c033f00ccccf3
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 18624693077
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c33c3c0f0003ccc0f00c3c3ccc03330cccc0f030000c3303000cc3f330
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd03337c0cd0cc34c0cd0c33400f1033c4f33c0ccf3333cfccf0300d
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3083cc2cc30833020c308f0c23c00bfccd0c00b3ccdf33343ccd3f337f002
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cfcc03f333cf3cf3f00ff3033303ccc0333f30bfcc2f00cf30f3
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 21184693077
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8caa96b5adbc8046596b5adbc88caa9035adbc88caa90000dbc804659001adbc804659035adbc8000000000a8940000075dca89400000bbaee18000000000001800464700000180000001eaee18000000d5dca894
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x51eaee50d0023200003d1d00000d5dc3281000050000050d00005bbaee50d046550007a4dc0000000003281002326b6eecd4000110007abc800232036eecd4046556b6ee4dc0000075dc3281
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 74816875464) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x4659035b793a8caa96b5b793a000111eaee92a04659001b793a8caa9035b793a002326b5b7765000110000092a0000000f57745046556b5b7725000006ddd774500232035b776500011bbaee92a
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x955326b5ad6df8cb326b5ad6df8cb32001ad6df95532035ad6df8cb32035ad6df0023200f57abb8cb320000d6df955320000068f8caa90000396a0023200000383002326ddd7abb95532001ad6df
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77349867190586) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77330887964453) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x7a00f576ddd76b5b7035b7001b71eaeebbaee6b6ee6b5ad035ad001ad0000d0000300000), (unpackWindows 6 4 5 0x46590465500232000118caa900000), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 74816875464) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 3) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 3) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77349867190586) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 3) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77330887964453) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 22464693077
noncomputable def c69tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c3ccc3f330000f03330000c3303000cc33330
noncomputable def c69tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0fc3cff0f03c3c3c0f3f03c030f33c3c
noncomputable def c69tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c69tlll c69tllr
noncomputable def c69tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400f10c3c4f33cf0cf0333ccccf3f33c
noncomputable def c69tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c037fcf10c0373cf1fc3c40cf10f3c4fcf1
noncomputable def c69tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c69tlrl c69tlrr
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c69tll c69tlr
noncomputable def c69trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd03334cccdf3334c0cd0cc34f30dfcc37c0cd
noncomputable def c69trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0833023cc08f0023f337fccd0c00bf002
noncomputable def c69trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c69trll c69trlr
noncomputable def c69trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccfcc2ff3083cc2cc308f0c2fc30b3cc2
noncomputable def c69trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cffc03f30cffccf3303cfc0f3333ccc03f
noncomputable def c69trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c69trrl c69trrr
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c69t⟩
theorem c69tlll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlll.values = true := by
  decide +kernel
theorem c69tllr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tllr.values = true := by
  decide +kernel
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c69tlll c69tllr (by decide +kernel) c69tlll_closed c69tllr_closed
theorem c69tlrl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlrl.values = true := by
  decide +kernel
theorem c69tlrr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlrr.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c69tlrl c69tlrr (by decide +kernel) c69tlrl_closed c69tlrr_closed
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trll.values = true := by
  decide +kernel
theorem c69trlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trlr.values = true := by
  decide +kernel
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c69trll c69trlr (by decide +kernel) c69trll_closed c69trlr_closed
theorem c69trrl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trrl.values = true := by
  decide +kernel
theorem c69trrr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trrr.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c69trrl c69trrr (by decide +kernel) c69trrl_closed c69trrr_closed
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 23744693077
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0003ccc0f00c3c0ccc33330000c3303000cc0f330
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0cc34c0cdf03340cf1f0cf3333c003c4300d
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30830c2cc308f0c20c008f002f33343ccdcf3343302
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f300ffc03f30cfcc0f33f308c033f00ccccf3
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 25024693077
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33c00cf0c33cfc0f3303c3c0f00c3cfccc333303ccc00330000c330300ccc0003c
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3373ccd33337c0cd03337cccd0cc340cf10c037f33ccccf0f33c003c4c0cd
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff308c033cf30bf0c20f308fcc2cc30833020c308f002ff3343002fc008f0c2
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cffc33f300fcfcf3ff3cfc03f0f3cff0f3333cf30f3303cc30f33c3cf3cf3
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1024693077
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c083cd300b033303403c03c4cf000c03303fc0f0d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 15232693077
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xd6b7aa9846a10d6be70035fc27686a976c7d8003435a76835a7eaa610000020d140005083451a3c0003000000000c0322c0003000009d40c0189400dd48
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xbf200348b400169d435000503140401400080d0059d420361bc34b7c886f76c7f41895d75db06250dd76c3494375db0d2575d76c000000c501
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 113917046684) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xd9e3690a1bc00f25a00d000408803675102200d0076908d6ac7f0a56a1b1faaf6961d76c9535a00358f6960376c95bf475db255a852deabd
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x35ac27863e96034a5dfa5876c95fefd1db257f35a5a7863cd68000f1f3505a78d4cd400007036a94b762aa1bec7f4c2bf20002c3cd4309e353
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 114467264682) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50975797) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x4b77f076cc275a7b1f75d0dd0d69d40d2003000), (unpackWindows 9 2 6 0xbf4bf286f6a96a135aa5800d000), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 113917046684) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 114467264682) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50975797) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 11456693077
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f03303cccf33034c0200c003c03c4302
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 21696693077
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3c343f13034ccd0cf0ff000f0cf000c03300fc00f1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccfcff3c0ff0ff33cf333c3ccfc23c08cc2c0cf3f3
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 24256693077
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03333cc0ff3034c0200c003c03c43c2
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 718133077
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff000f0f3000c0c300cc0cf0
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc00e00ccc023c340cd0f34f02
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 750133077
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203c4c0d333433c3cf003c00c3c30f0f3f3c
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cfc3e0cf803e330bcc230f8f3e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 5825493077
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff000f0f3000c0c300cc0cf0
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc023c340cd0f34f02
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 18625493077
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203c4c0d333433c3cf003c00c3c30f0f3f3c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfccf3f3ccc33330bcc2f0cc03f
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 23169493077
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c20c0cc0d00c003c03c4c02
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1813077
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2f0c8cf2f334c0d3334c32fcf033c3cf003c00c3c30f0f00f1
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 450293077
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc0303c403000f0c0d
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 533493077
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c0e03c403000f0c0d
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 536693077
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc32303800d00c003c03c4c0d
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 565493077
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80f100c003c03f0c0d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 568693077
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33cf8f3230fbc030334c0d3c3403c00c033003c4c32
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 14658293077
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccf2f334c32f3c8c0dfcf00f10cf0030f0c003c3cf0ccd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1986293077
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c433c3cf3f3c00f0c3c00c3030f0c3c3c
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc33f334c323037c0d3337c32
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 3266293077
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f3cfcf3031c0f033c00c3c3000f333c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc333337ccd03c70f13034c32
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 4546293077
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f3cfcf00f1c0f033c00c3c3000f333c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33f0ccc323337ccdc0c8cf2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 5826293077
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3303c00cf3c33c3ccc3f330000c33030fc0c0003c
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd3c337f0cd0f334300d3ccf3f33c003c7c0cd
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cbf0f20f3cb3cf20c3cb30f2ff33430323c0c8f0f2
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f3c03ff00f3cc3fc0f3f00ccf033fc0cfccf3
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 8386293077
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0f3cfcf0c3c00c3c3000f3c3c
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cfc323337ccd30c8cf2
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 9666293077
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0f3cfcf0c3c00c3c3000f3c3c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0ccc32f034ccdf337c32
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 12226293077
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0c034330d003c4f33cfccf00cf1030f0003cfc0f3f030000c0303000cc0333c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00f0003ff0333c3cc300f000ccf0f2fc3cbf032fc33430320ccc8f033
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 14786293077
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 16066293077
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf2f0ccc323337ccd33c80f1fcf3c310cf0030f0c003c3cf0c0d
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 17346293077
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf2f0cfc32f334c3233c8c0dfcf00f10cf0030f0c003c3cf0ccd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 18626293077
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 22466293077
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1048693077
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc32f0380f100c003c33f0c0d
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 2370293077
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3cfcf00f130f3c3c00c303000f033c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc33f334c323037c0d3337c32
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 4930293077
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000004d1f126c98134cd803e604d33600f9d334cb000000000600000000a8949b274cd32c000053347bc
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7e699a4d001e9a669359366699a4d7cd99a669359362699a4d64ec0026875f3b0009a1d00220026935f362699a4d
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x193666999d264d89a66749f3626999d2001e9a66749f3600099d27cec0000e0800880009aa64d8002674800780099d2
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf9d3346679b2604d199c0f981346679b274cd199e6c98000b27001f9a6674a76380004830466000120c0f98000b27
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2144906877394) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733824611202) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x334ca699a66804d00048000), (unpackWindows 9 3 5 0x3e7664ec07ce6c98011001ef9b19360000), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2144906877394) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733824611202) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 15170293077
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 17730293077
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0cbccd30c8cf23037f3c03c433c00c003c3cf0ccd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1160693077
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d03c700d3034f3000c0c300cc003c
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bc33fcccf3203370cd30c8cce
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1176693077
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c830d3c340f100c003c3034f32
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1205493077
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f80f100c003c0ff0c0d
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1208693077
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33ff8f3233fbc330f34c0d3c3403c00c033003c4c32
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 399413077
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340fc03c4f3000c0c300cc003c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0e0334c323cc8f0e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 527413077
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380f100c003c03f0c0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1039413077
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03f00f13034ff000c033033c003c
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e30c8f32303b033
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 495413077
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80f100c003c03f0c0d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 14095733077
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff000f0f3000c0c300cc0cf0
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0ce00fcc323c340cd0f34f32
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 159733077
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330c80ce03c403000f0c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 14127733077
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c3203c4c0d333433c3cf003c00c3c30f0f3f3c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff8c3ff0ffcfe0ff80fe33cbcf233f8ffe
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 5827093077
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c3c330f3003c0c0f00c3cc0cc0c330000c0303000cc0003c
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc34300d0cc37330dc33c4ccf1003c700f1033c43cf1
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f30003c0033c00cc00f30cccb3332c033430323c0c8f332
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0ccfc333ccccf0033f00cf00c3f030f30c3c30cf
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 10307093077
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c8c0d3c3433c00c003c03c4332
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 18627093077
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c80f13034ccd0cf0f3c00c3c3000f3f3c
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3cbc3330fccff
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 717333177
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1030f000f10ffc03cf00cfc0003c0fcc0333003cc03c30000c0303000cc030f0
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f33000cc000e030380c3303f340ccd00f343f0d0f034330d0033400c2
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1037333177
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c43f1303403c00c00f00fc033c
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e3f340c20038033
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1133333177
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf30cf80c200f8c330334c0d3c3403c00c033003c43cd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 509333177
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf13fc4c0d3cf033100c003c30f00f1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cf80fe030c0c2fc37ccdff3403e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 4864693177
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f0330800020030800330c03400f100fc4003c000c000f000cf030cd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 5824693177
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1030f000f10ffc03cf00cfc0003c0fcc0333003cc03c30000c0303000cc030f0
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f00ccc0033030cc0f3303f340ccd00f343f0d0f034330d0033400c2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 10944693177
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3fc003c03c4f3000c0c300cc0cf0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c333003c0c203343cd0008033
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 14080693177
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030803f0334c0d3c343cd00f0cf03fc033000c0c303cc00f1
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 16704693177
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c00f0f1303703c00c003c03c4c02
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 17024693177
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf034330d003c40cf10c0343330000f03c30000c0303000cc00c3c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f30c0cc0c33330c00c23000c3c020333430020cc08cc03
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 17664693177
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0343f0d003c40cf10c0343ff0000f030f0000c00f300f3c00c3c
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f33cccc3f333fcc00c2300cc3c0203f3430020fc08cc33
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 19008693177
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3fcc03f3ccc0c230cccf30334c0d3c3403c00c033003c43cd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 3853973177
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf303cfcc003c30f0330ccc0c3000c3030f0c0f30
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c40313cf3f3cc0c4331
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33400203370cd333730d3c37c0df3c4c0d0c37f0d
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30ff33800fc03c0cec338cc2030b0c2f308cce
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 16653973177
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce00fcc023037c0d03080f133c4c3c00c003c0cc400d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 93973177
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4c3c00c00f000f033c
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c2033bf0d3037c0d3c34ccd
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 157973177
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc0df0340c20cc40f100c003c30f0cf1
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 221973177
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc0df0340c20cc40f100c003c30f0cf1
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 413973177
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0ff0df034f0d03080f133c4c3c00c003c0cc4c0d
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 605973177
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3030308f0dfc340ce30340f133c4c3c00c003c0cc7c0d
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 733973177
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3c0cc40f13fc003c00c033033c0c3c
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffcd03080cefc37ccd3037c0d3c343cd
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 797973177
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc0df0340c20cc40f100c003c30f0cf1
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 861973177
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333080cefc3430d3c340c230340f133c4c3c00c003c0cc7c0d
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1053973177
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4c3c00c00f000f033c
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0c2033bf0d3037c0d3c34ccd
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1117973177
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0ccff0df034f0d03080f133c4c3c00c003c0cc4c0d
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1181973177
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0ccff0df034f0d03080f133c4c3c00c003c0cc4c0d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1245973177
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3033833303cffcd3c37f0df3340c2
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 3885973177
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c433103c7c3c00c003c30f0c31
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe303c0fef0370020308cfe
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16685973177
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3ff037c0203080f133c4c3c00c003c0cc4c0d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 125973177
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc433103c4cf13cf00fc00c003c30f03fc
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303083c203fbccdf034f0dfc37fcd
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 189973177
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303080fefc37c0d3c340cd33c433103c403c00c033030f0c0d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 253973177
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc0df0340c20cc40f100c003c30f0cf1
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 445973177
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc40f133c4c3c00c033000f0f3c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c203fbccdf034f0dfc37fcd
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 509973177
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c203fbccdf034f0dfc37fcd
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 637973177
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f80030c0ffcd3c37f0df3340c2
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 765973177
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc433103c4cf13cf0cfc00c003c30f0ffc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303080fe0ffbccdf034f0dfc37fcd
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 829973177
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303080fefc37c0d3c34ccd33c433103c4c3c00c003c0cf0c0d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1085973177
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc433103c4cf130f033c00c03f000f0f3c
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcd03080fe3337ccdf034f0dfc34fcd
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1149973177
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f10cf0f3c00c003c30f0331
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcd03080fe3337ccdf034f0dfc34fcd
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1213973177
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3c203fbfcd3c37f0df3340c2
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1277973177
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0c203fbccdf034f0dfc37fcd
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 129493177
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30830303c403000f0c0d
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2817493177
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d030830330c7c3100c003c00c40f1
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 4097493177
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c3303400200c003c03c40c2
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 9217493177
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d030830330c7c3100c003c00c40f1
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14337493177
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1030f000f10ffc03cf00cfc0003c0fcc0333003cc03c30000c0303000cc030f0
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f0330c03030030c003f03f340ccd00f343f0d0f034330d0033400c2
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15617493177
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c20c0c0c3f0c40f100c003c30c4c0d
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 16897493177
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030cc0d00c003c03c4c02
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 455893177
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31fcf0031f0c433c30f3c3c0cc003030c3c3000f0f3c
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccef3380c23337ccd033bf0dcc34f0df03400dc034c0d0c340cd
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 459093177
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c7f031030c43331fc0f03031000c0003c3c0f0f031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00300c0cf0cefc338c0033003bc00efc03700020030830ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 468693177
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4f31fcf003130c7c3c0cf003c00c033030f0f3c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0c0c0c20338ccef034f0d03c7cf13037f0d
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 471893177
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c7c310cc4f31f0f003100c003c30f0c31
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0c0c0c20338cce0c34f0df3c4c0df037f0d
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 475093177
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0df3c7f3103c4c0df0c403130c4c3c00c003cf0f0f31
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303333bf0e033bcce0c38c0ef0380c200083020038f0e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 484693177
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc403130c7c31f0f0f3c00c003c30f3f3c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0fe33fbcfe3c37f0df3c4c0df0340c2
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 487893177
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c313cc7f31f0f003100c003c30f0c31
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303f8cfef3fbf0d3037c0d3c340c2
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 500693177
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fff003130c4f31
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34f0dffc4c0df037f0d
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffefffbcfe0f080fe33f83fe
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 503893177
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1f0c403130c4f313cf3c3c0cf003c00c033030f3f3c
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333fbcfe0308fcdff340fef337f0d3337c0dffc4c0d3c343cd
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 507093177
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c7ff1fcc7c313cc40f100c4f3cfcf0c3c00c003cf0f0c31
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83030ff8cfef3f8ffe0f0bfcd030bf0df034f0df3340fe
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 772693177
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080ce03c4cf100c003c30f0c0d
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 775893177
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc0df0340c203c4cf100c003c30f000d
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 779093177
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc00ce000cc00c23c03400020003830f1fc0c400f10c0c40030000f0303c3c0c4300d
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 788693177
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0ccff0df034f0d03080f133c403c00c033030f0c0d
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 791893177
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc0df0340c20cc40f100c003c30f0cf1
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 795093177
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0df3c40f133c4c0d3cc4c31f0c4c3c00c003cf0f3f31
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc333333bf0e033bcce0c38c0ef0380c200083020038f0e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 798293177
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080ce03c4cf100c003c30f0c0d
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 804693177
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080fe03c4cf100c003c30f0c0d
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 807893177
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080fe03c4cf100c003c30f0c0d
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 820693177
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f130f033c00c03f000f0f3c
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffcd03080fe3337ccdf034f0dfc34fcd
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 823893177
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303080fefc37c0d3c34ccd0fc40f133c4c3c00c003c0cf0c0d
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 827093177
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf13fc4f3c00c003c30f00f1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c203fbfcd3c37f0df3340c2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 830293177
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83333334f0dfc340c230340f133c4c3c00c003c0cf3c0d
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 3393493177
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc20cccc0d00c003c03c40c2
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 3457493177
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308cc2c3c4c0d0308c31f0c703c00c003cc0c40f1
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30ffccccf30ccf3333ccfcf3
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 4737493177
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f03cc33f0cc333303700200c003c03c40c2
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 9857493177
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc0d00c003c03c40c2
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 16257493177
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f030833333cc0f100c003cf0c4c0d
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 17537493177
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333ccc3f3037c0200c003c03c40c2
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 22657493177
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f030833333ccc0d3c3433c00c003c03c4ccd
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 3854613177
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40c3c0f0f0003c0cfc03ff00c0f030f003cc03f3000cc000300c0c03c300ccc03cf0
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c00ce0003c0f32030c80332003c80fcd0333403cd0fc34300d0f034330d003340032
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 16654613177
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032cc33430320c034f33c003c430cd30cf0f03c00cf0003c000c0f0300c0f0333c
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033fcf3380cce0f338003f0c33b3cf2003380cf20c3cb30f20f3cb30ce
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 158613177
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f203380f100c003c30f0c0d
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part158
