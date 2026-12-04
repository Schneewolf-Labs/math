import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2042M : Machine 4 := unpackMachine4 870303277
noncomputable def c2042tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c3f330cfcc3ff30cf0c3fc30000c33030fc0c33330
noncomputable def c2042tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc030300ccc030f00cfcfc33ff0cf3c3fcf0ccfc3fff0
noncomputable def c2042tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2042tllll c2042tlllr
noncomputable def c2042tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33f30c0fc333f0c0cc33330ccf030fc0cff030f30c
noncomputable def c2042tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3333cc3cf33f3cccf330fccccc330f0ccfc333fccc
noncomputable def c2042tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c2042tllrl c2042tllrr
noncomputable def c2042tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2042tlll c2042tllr
noncomputable def c2042tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc43331cccc4f331cc0c4f031fff3000310c0c7f031
noncomputable def c2042tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c037c00d0c037300d003c4000dcfcc4ff31ffcc4c00d
noncomputable def c2042tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2042tlrll c2042tlrlr
noncomputable def c2042tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc37fc0d0cc37330d0f0373c0d03034cc0df3034fc0d
noncomputable def c2042tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccdf0334f0cdfc337ff0d0fc373f0d3fc34c0cd
noncomputable def c2042tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c2042tlrrl c2042tlrrr
noncomputable def c2042tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2042tlrl c2042tlrr
noncomputable def c2042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2042tll c2042tlr
noncomputable def c2042trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff34cfcdf3f34ffcdf0f34f3cd3f337fccd30f37f3cd
noncomputable def c2042trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cbcf32003c8c0f230ccbc332f00c8cc32f30c8cf32
noncomputable def c2042trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2042trlll c2042trllr
noncomputable def c2042trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8c03ef00f8f03ef0fc8cff2f33c803f230fcbcff2
noncomputable def c2042trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfbf33e33cfbcf3e30cfbc33ef30f8fc3eff0f8f33e
noncomputable def c2042trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c2042trlrl c2042trlrr
noncomputable def c2042trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c2042trll c2042trlr
noncomputable def c2042trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fbf0fe033f8ccfe0c3fb30fe003f8c0fef03f8f0fe
noncomputable def c2042trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff8f3fefcff8cffe30ffbc3fecf3f8fcfeff3f833fe
noncomputable def c2042trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2042trrll c2042trrlr
noncomputable def c2042trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3cc3ccf0f33fffbfffe0c3cff0f3
noncomputable def c2042trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcff3f30cfcf33f33cfcc0ff3
noncomputable def c2042trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2042trrrl c2042trrrr
noncomputable def c2042trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2042trrl c2042trrr
noncomputable def c2042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c2042trl c2042trr
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c2042t⟩
theorem c2042tllll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllll.values = true := by
  decide +kernel
theorem c2042tlllr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlllr.values = true := by
  decide +kernel
theorem c2042tlll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2042tllll c2042tlllr (by decide +kernel) c2042tllll_closed c2042tlllr_closed
theorem c2042tllrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllrl.values = true := by
  decide +kernel
theorem c2042tllrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllrr.values = true := by
  decide +kernel
theorem c2042tllr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c2042tllrl c2042tllrr (by decide +kernel) c2042tllrl_closed c2042tllrr_closed
theorem c2042tll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2042tlll c2042tllr (by decide +kernel) c2042tlll_closed c2042tllr_closed
theorem c2042tlrll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrll.values = true := by
  decide +kernel
theorem c2042tlrlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrlr.values = true := by
  decide +kernel
theorem c2042tlrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2042tlrll c2042tlrlr (by decide +kernel) c2042tlrll_closed c2042tlrlr_closed
theorem c2042tlrrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrrl.values = true := by
  decide +kernel
theorem c2042tlrrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrrr.values = true := by
  decide +kernel
theorem c2042tlrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c2042tlrrl c2042tlrrr (by decide +kernel) c2042tlrrl_closed c2042tlrrr_closed
theorem c2042tlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2042tlrl c2042tlrr (by decide +kernel) c2042tlrl_closed c2042tlrr_closed
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2042tll c2042tlr (by decide +kernel) c2042tll_closed c2042tlr_closed
theorem c2042trlll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlll.values = true := by
  decide +kernel
theorem c2042trllr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trllr.values = true := by
  decide +kernel
theorem c2042trll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2042trlll c2042trllr (by decide +kernel) c2042trlll_closed c2042trllr_closed
theorem c2042trlrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlrl.values = true := by
  decide +kernel
theorem c2042trlrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlrr.values = true := by
  decide +kernel
theorem c2042trlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c2042trlrl c2042trlrr (by decide +kernel) c2042trlrl_closed c2042trlrr_closed
theorem c2042trl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c2042trll c2042trlr (by decide +kernel) c2042trll_closed c2042trlr_closed
theorem c2042trrll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrll.values = true := by
  decide +kernel
theorem c2042trrlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrlr.values = true := by
  decide +kernel
theorem c2042trrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2042trrll c2042trrlr (by decide +kernel) c2042trrll_closed c2042trrlr_closed
theorem c2042trrrl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrrl.values = true := by
  decide +kernel
theorem c2042trrrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrrr.values = true := by
  decide +kernel
theorem c2042trrr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2042trrrl c2042trrrr (by decide +kernel) c2042trrrl_closed c2042trrrr_closed
theorem c2042trr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2042trrl c2042trrr (by decide +kernel) c2042trrl_closed c2042trrr_closed
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c2042trl c2042trr (by decide +kernel) c2042trl_closed c2042trr_closed
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 870375277
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd562000f3753790003cb55562000f37409b80797c806aa01e7512baa8079d440000000ca041aa807953c026e000e45000065f9d24aaaa00014300000000180bc9a0000602b1b8000180aeaa0001432aaa8079d44
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2baa80078abaaaa001e2ac1aa80078ab00343cbeb9955d0003ae6d574000eb980000ca748300120196e795588000b9ed5620002e78000006538255540000e0b55500003824de40001a3b5550003ae6
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1223883997) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e5e01940018000), (unpackWindows 13 3 5 0x6aba5574006809bd75506ab55553796ab15563aaa80048000), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1223883997) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 870383277
noncomputable def c2044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcccff3033ccccf30f3cccc03330cc000c33030fc0c0f0cc
noncomputable def c2044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd3c3f73ff13ffc4c0fd3cfc40ff1003c433f1ccfc43ff1
noncomputable def c2044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2044tll c2044tlr
noncomputable def c2044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e303f80ff2300fbc03ef3ff4c032ccff40ffd33ff403f2
noncomputable def c2044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f303fcc3ffecfff830f303ff8cffe30ffbc3fe0cffbcffe
noncomputable def c2044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c2044trl c2044trr
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2044t⟩
theorem c2044tll_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tll.values = true := by
  decide +kernel
theorem c2044tlr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tlr.values = true := by
  decide +kernel
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2044tll c2044tlr (by decide +kernel) c2044tll_closed c2044tlr_closed
theorem c2044trl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044trl.values = true := by
  decide +kernel
theorem c2044trr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044trr.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c2044trl c2044trr (by decide +kernel) c2044trl_closed c2044trr_closed
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 2150247297
noncomputable def c2045tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf33ccc0f300cc00c000cf0330cc
noncomputable def c2045tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8ff2ffc83f203c70f130cb3f2
noncomputable def c2045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2045tll c2045tlr
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfc03c0cf0f3fff3cfccff3c0ccffefff80330fcc00f
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tll_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tll.values = true := by
  decide +kernel
theorem c2045tlr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tlr.values = true := by
  decide +kernel
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2045tll c2045tlr (by decide +kernel) c2045tll_closed c2045tlr_closed
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 5990247297
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8ffeffcb3f23fc8cfe30c80f1c3c7ccc00c3c0cff303f2
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cf003cff3ffcc3f300cf033cfcf00f
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 12390247297
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc320c0cbf0320f0c8ffcc000c0f0cc3cf3000f1
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffc833fe0fffbf3f2fc3c803f20cfc83ff2
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff003c0c0ff303cff3300cccf33303ccc0ff3
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf3cf3c0fcff3f3c03cf0033fc0cf3c33fc3cf
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 18790247297
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cbfcc00c3c0cf3300f1
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfecfc8ff2ffcbcfe
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2048tll c2048tlr
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfc330fcf3f3ffcc0ff
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 22630247297
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc33fe03fccf0f1000c0f0cc003c403f2
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 23910247297
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f8ff2ffc83f233cbcf2cfcb0f1ff300f1f330030f030ccc3f30c32
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0ffcff30fcf3f3fff83fecff8ffec0cfff3
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 870247337
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2ff300f133f8f0cfc30c0c00c000cf033ccc
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 870255357
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccc3c03f000c303003c33f0
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3f233f83fe303430d33c43f13fc4f0d
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 870295357
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8c0d3c343f200c7cccff33c0c00c000cfc300f1
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 870303357
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8c0d3c343f203c7fcc00c7f0c00c3c0cf33000d
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 870311357
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f333f833e3cf8ffe00f83320fc83cd0334ccd3f34c3e
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 870375357
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8c3d3cf43f20cc7cccff33f0c00c3c0c03300f1
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 870383357
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc8f3d03f4cfe0fc7fcc03c7f0c00c3c0cf330c3d
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 870391357
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff83f230f4f3d03c80fe
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 870263377
noncomputable def c2059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d3003400f1000c70031c03c4f0cc3c033f00c3c3c000303c0c3f030fc3c3f0cc
noncomputable def c2059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc803f2c0fc8c0f2003cb00f2f03c8f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c2059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2059tll c2059tlr
noncomputable def c2059trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffb33fe3cffbf0fecc3f8f0fe0cffbf33ecccf8f33efc0f8303ecc0f8f03e0ccf830fe
noncomputable def c2059trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c2059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2059trl c2059trr
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2059t⟩
theorem c2059tll_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tll.values = true := by
  decide +kernel
theorem c2059tlr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tlr.values = true := by
  decide +kernel
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2059tll c2059tlr (by decide +kernel) c2059tll_closed c2059tlr_closed
theorem c2059trl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059trl.values = true := by
  decide +kernel
theorem c2059trr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059trr.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2059trl c2059trr (by decide +kernel) c2059trl_closed c2059trr_closed
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 870295377
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3030cfc33cccf3c3ff000c3c30fcc3c0c
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30fc8c3e3334fcd00c8f3e
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 870303377
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e33f8ffe03c83f20c34ccd3f34c3e
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 870311377
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f1f033f0cf333cf03fc3f3000c3c3033c3ff0
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0fc8c3e0f34fcd0cc833e
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 870375377
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0cf3303ccf3c3ff000c3c30fcc3c0c
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30fc8c3e33f4ffd0cc8f3e
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 870383377
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7ff000c3c30f3c3c0c
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3e0ff4ffd0fc8f3e
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 870391377
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccf3c0ff000c3c3033c3ff0
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fccf3e33f83fe0fc8c3e33f43fd3ff433e
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 2150247397
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccc3c03f000c303003c33f0
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3cffe0fccc0f0fc8cfe33c43f13fc43fe
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 8550247397
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f333fcc03c7c0c00c03300033f0c
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0330fc8cfe3ff83f3
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 12390247397
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c323cc8cf2f333fcc00c3c0cfc300f1
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3c0cf0ccc3f333f8ffe00cc00f
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 16230247397
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3ff83f233f83f3f3c7c3103c7ccc00c3c0cff33ff1
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 21350247397
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7f0c00c03f0f0300cc
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fccc3f3cfcffe0fc8ff233f8333
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 23910247397
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fcffe0fc80fe33f83f3
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 25190247397
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f333f8ffe30fffcc03c7f0c00c3c0cf3303f2
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 870263437
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcff0fef03c803f20cff8f0cd003c7c00d3c3f00030fc0c3f03cc00c7f0cd
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 870295437
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcffcd0fc8cfef3343cdfff00f13334fcd
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 870303437
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3034031f3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f303c83f233fbccd3f37f0d0c34f0d3337fcd
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 870311437
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf13337cfcf0f3f3cfff3cf03fc3f3000c3c3033c3ff0
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff83f230fbfcd0f34fcd0cc833e
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 870375437
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffef3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 870383437
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe3ffbffd0ff4ffd0fc8cfd03c43f1f3f0030f0c3c3cfff3cfd
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 870391437
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff8cfef3f43f20ff80f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 870255457
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03fcc33fefc03403f23cff800f13c3c4f0fc000c3c030fc3f3f0f1
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 870295457
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7ffcf0c40f13cf3f3c00c0c3cf0f3cfc
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f8ffefff83f2f037ccdff34cfe
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 870303457
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400dfcc40f1f3c7ffc00c7f3c00c3c3cf3f3c31
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f333fbcfe3ffbfcd03cbf0df034f0df3343f2
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 870311457
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3fc3ff0f0f0cf000c3c30fcc3cf0
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f230fbfcdf3343cd3f34332
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cfcfe3cfbf3e33f8ffe
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 870375457
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfe3ff83f2f3f7ffd33f80f1fff3c31f3f0030f0f0cfc3ff3c3d
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 870383457
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f1f0f7ffc00c3c3cf3f3c31
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfe3ff83f20ff4ffdfff4cfe
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 870391457
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe33fbffd0fcbcfef0f7c3103c7cfc00c3c3cfff3cfd
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 870271477
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33403f2f033400cdc0334f0cd003c4f0fcfc3f33030000c03030fc0c300f1
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ff3fcff80ff3f3fcff03e0cffb003ef0fc8003ef00fb33fe
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 870311477
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cde000e8b40998071a35026718c634000cc6318d00000000ca0409b80718d0026638c63400998003794000000006026f580001804cda000e34000c8e318d0
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x329d20c0004687483000118d329809980746be001238d2f39337800058e001201966780000065382001238c69740004631a65000118d0e08004c63499e
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281563213) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118d23188e3100e201940018000), (unpackWindows 4 3 5 0x26699bc0048000), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281563213) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 870351477
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc03f2fc0f833fe003c4f0fd000c3f0303c3f3f0fd
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 870383477
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c66dbb6372af98eed8dc9c663bb6372af9b6ed8dc026a000de5009ab6f979400000000602af580001809c56000060271980038dc
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabe776ddb1409addb76bdabe601ddb1671980776c57ce2000eeb63388003bad0000dbe4a040005db7ca54d5e000eeb409a80776bd
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17c94e080048eedbd50012dbb6f5400000653824d5edbb6f35f38b6edbcd4d5e3bb6f35f388eedbcd8ce23bb6f36338b6edbcd
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1929d20e338ddb79b64d5f76de7980000ca74837ce201de6da33880779b68ce200016380048065a9e00137c96a79f38ddb79b6
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161806) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687002965701) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x36f9bb6e01ddb768eedbe4a01940018000), (unpackWindows 8 3 5 0x26b38ceaf9c6717ce29abc0048000), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161806) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687002965701) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 870391477
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03fcc33fe00fcbf03e3cff800f13c3f4f0fc000c3f030fc3f3f0fd
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 2150247497
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3030c0f30fc
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc8cf1fff00f1c3c7cf1
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0cc3f3cff8ffe33fbcfe0ffbffe
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffccc0ff03fccf
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 5990247497
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cbffc00c3c3cf3f00f1
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffefff8cfecfc8ff2ffcbcfe
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2093tll c2093tlr
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3fc0f003f00f3fcfc330fcf3f3ffcc0cf
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 12390247497
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fff800330ffc803f20cfc833fe0f0c800f10c0c8f3fc000c0f0fc3fff030f2
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcffcf3c0fcffc33cff0f0033c03cfff03ff00f0f03c300f03fcc000f3c03cf30f
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 18790247497
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcff0fccffef0cfc3f0fc80f1f0cbcfc00c3c3cfff0cfe
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 21350247497
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff3ffc03c7cfc00c3c3c33f03fc
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f333f8ffef0cfc3f
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 23910247497
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f1f0c83f2f3f0ffc00c3c3c33f3ffc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3ffc330ff8ffefff83f3
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 25190247497
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc320fcbffc00c3c3cf3f00f1
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 870247537
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc80f10fc4cfe3ff3cfc0ff3c3c00c03f033f3ffc
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 870255557
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00c303cf0f0cfc
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3f233f83fe33343cd33c43f13fc4fcd
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 870263557
noncomputable def c2101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d30337000d003c700f130037f0fc000c7f03c000c0f03c3c3f30031
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f200fcb00f2fcf3400f2303c833cdccf34f0cd0c33730cdfc334f3cd
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2101tll c2101tlr
noncomputable def c2101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcff3feccff8f3fe00fccf0fefc3f830fe30fcbc3f2cc3f833fe
noncomputable def c2101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3f30cfcf33f3fcfcccff3
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2101t⟩
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tll.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlr.values = true := by
  decide +kernel
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trl.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trr.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 870295557
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f23334fcd33fbcfcfff033c00c3c3cfcf00f1
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 870303557
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8ccd3f343f203c7ffc00c7f3c00c3c3cf3f030d
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 870311557
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0fc8c3e0f34fcd0cc833e
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 870375557
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f233f4ffd33fbffc03c7cfc00c3c3c0ff03f1
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 870383557
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f20ff4ffd33f80f10fc7cfc00c3c3cfff0cfd
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 870391557
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8ffe0fc83fd3ff4cfe03c4ffcfff0cfc00c3c3cf3f0cfd
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 870247577
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ffbffc00c3c3cf3f00f1
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 5990247597
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffef3f8ffeffcb3f23fc8cfe30c80f1c3c7cfc00c3c3cfff03f2
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 12390247597
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c323cc8cf2f3f3ffc00c3c3cfcf00f1
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0ccc3f333f8ffe00cc30f
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 14950247597
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfe3ff83f3fff00f100c3c3cf3f03f2
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 18790247597
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ff0cc3f333fccfef0c83f2fff0030f0f3cfc03c4ffe
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 21350247597
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 23910247597
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 25190247597
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 873455257
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3c3c7f0f1fc0370031000c3c030f003000f1
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fcff8f3f3fcfcc33fef03c803f2fc3f8f3fe
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 873455277
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334f0f13c034f031000c3c030f003000f1
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf33fef03cf30fe00fcb303e0c3f833fe
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 873455337
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c70cccf3030c003300ccc330f03cc3f30f0c0030c0c0c30ccc33f0
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff8cfeff343f20ffbccd0334ccdf037cf13fc7ff1fc34fcd
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 873455357
noncomputable def c2119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300ccc330f000c3030ccc33f0
noncomputable def c2119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c7f3130c7c313cc40f1
noncomputable def c2119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2119tll c2119tlr
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfe03f8cfe0ffbfcdf334fcdfc34c0df034f0d33343f2
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2119t⟩
theorem c2119tll_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tll.values = true := by
  decide +kernel
theorem c2119tlr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tlr.values = true := by
  decide +kernel
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2119tll c2119tlr (by decide +kernel) c2119tll_closed c2119tlr_closed
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 873455437
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f0cdc03c400cdc0337003cf00f33030000c03030000f000f1
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff30cffb33fe00fcb03f2f0fcbf3fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 873455457
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33430f1cc3c7300df00f33031000c0c030300f000f1
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff330ffbc3fe0cffbc0fe3c33403f2303f803fe
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 873455537
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe0fc8cfe3ff83cd3f34ccd0fc7c0df337fcd
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 873455557
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1c3f33fc00c3030c0f00f1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffeff343f23337ccd3f34cfe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 873455597
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd3f37c0d33c7cf133373fcf0c703c00c3030c3f00f1
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcc3fe3ff8cfe0fcbc3ef3fbffe
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 8553479217
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c0ff300fc833fe0003c00cd0c334f030000c03030003c4f0cd
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 14953479217
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f0334f0cdfc33700f1003373030000c03030003c700cd
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fcfff3fffcc003f03fcf0ff30cffb33fefcffbcff3
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 21353479217
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f343fcd0cf340ff13c334f3cd3ffc00ff00ffc033f0000c0f0f03cfc000f1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc0ff3f00fc33fe00fc80ff20fffbc0ff
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 873495237
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c0c0c30f0cc3c03f000c303003c33f0
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3f233f83fef334fcd3fc7c0d3337fcd
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 873495337
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2f337fcd33f80f1f034c0c00c000c3c33f0d
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 873495357
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2f337fcd33f800df034f0c00c0c0c03c7f0d
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 873495377
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df037cf1fcc40f1ffc4c31f0c4c0c00c000c3c30f31
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cf80fe3ff83f200fbfcdfc37ccd00c8c3e
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 873495437
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcffcd0fc8cfef3343cdf037f0d3334fcd
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 873495537
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffeff37f0df3343f20fc40fc03c4c3c00c03f03cf3c0d
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 873495557
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbccdff34cfefc340f1f034c3c00c03303cf00cd
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 873495577
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df034f3c00c003c30f00f1
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff83f2f337fcd03c80fe
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 873503217
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03cbccdff343f23c34c0df0340f100c00310037f0d
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 2153519217
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1f0340f133c43f1c3c03f000c303003c33f0
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3cffe0fccc0f0fc8cfef334fcdff343fe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 873535237
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03fcc33fefc3f403f23cff8f0f1fc3c7f00c000c3c030003c4f0fd
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 873535337
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcfffd0fc8cfe33f7cfd03c7c3dfcf4ffd
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 873535537
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ffbcfd0fc7c3d33f7ffd
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 2153559217
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fc03cf3fe00fc833fefcffbf0f13c3f400f1000c3c0303c3c7f0fd
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 14953559217
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f00fc833fe03fccf0fd000c3f030003c7f0fd
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 873575237
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f23c3f400f1c03c7f0fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3fe03fcf33fef0fc833fe3cffb0ff3
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 873575257
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ffb3fdc3f7cfd0ff7ffd
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 873575337
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2f3f7ffd33f80f1f0f4ccc00c030c3f33f3d
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 873575357
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffefff7f3df3f43f2f0f40f10fc4ccc00c00f03f3033d
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 873575377
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3dfcf4ff133c7cf1ffc7c31fcc43cc00c0ccc3f300f1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3fe3cf8cfe3ff83f230fbffdf3f4ffd0cc833e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 873575437
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ffbffdf0f4cfdf3f43f2
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 873575537
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbcfdfff4cfe0fc4ffc03c4cfc00c03f00ff3c3d
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 873575557
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc83fdfff4cfef0f40f10fc4cfc00c03f03ff3cfd
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 873575577
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8ffe0fc8ffdfff4cfe33f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 873583217
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f23ff7ffd33f8cfdf3f43f100c00f1f0f43fd
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
