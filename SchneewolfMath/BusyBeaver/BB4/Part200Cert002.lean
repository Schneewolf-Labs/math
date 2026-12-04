import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c137M : Machine 4 := unpackMachine4 89471457
noncomputable def c137tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfc003f0c0fc033f0c33c000c0c03c330f0cf3c
noncomputable def c137tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc43c31cf0c4303130ff00ffc33ff33031
noncomputable def c137tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c137tlll c137tllr
noncomputable def c137tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc73cf1ccfc400f1cccc43f31cfcc730f1
noncomputable def c137tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3343f0dcfc34330dcc0343c0dcf037330d
noncomputable def c137tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c137tlrl c137tlrr
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c137tll c137tlr
noncomputable def c137trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332cff34c032330cb33cd0f3373ccd0cf343fcd
noncomputable def c137trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33038cff23003803f2303c80cf2333c8c3f2
noncomputable def c137trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c137trll c137trlr
noncomputable def c137trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30cc3ce33f380cce33c3800ce30338ccce
noncomputable def c137trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c30f30f3cc300f0f33c3
noncomputable def c137trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c137trrl c137trrr
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c137t⟩
theorem c137tlll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlll.values = true := by
  decide +kernel
theorem c137tllr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tllr.values = true := by
  decide +kernel
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c137tlll c137tllr (by decide +kernel) c137tlll_closed c137tllr_closed
theorem c137tlrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrl.values = true := by
  decide +kernel
theorem c137tlrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrr.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c137tlrl c137tlrr (by decide +kernel) c137tlrl_closed c137tlrr_closed
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trll.values = true := by
  decide +kernel
theorem c137trlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trlr.values = true := by
  decide +kernel
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c137trll c137trlr (by decide +kernel) c137trll_closed c137trlr_closed
theorem c137trrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrl.values = true := by
  decide +kernel
theorem c137trrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrr.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c137trrl c137trrr (by decide +kernel) c137trrl_closed c137trrr_closed
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 95871457
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd03fc43ff10c3c40ffc003c433f133fc0c3f003fc0c0f0000c0c03000fc003fc
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c0fc30cc0ccfce0c00c0f0330f38c0ce00f380ff20ff3403f2300380fce
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 118271457
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33403cd03ff000f103fc40ff00ffc003f0000c030f00cfc003fc
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff80fc300ff8c3fe03ff8c03e003f803f203f343fcd03fc8c0fe
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 121471457
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf340ff10ffc430cd003c430f1000c003fc03ff033f1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc330ff80ffe33ff8c0fe00fc80ff2300f803fe
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 127871457
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400f1cc03403fc000c0c03c303f33031
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c33c3ccf0c30c300fc8c03e303fb30c3
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1347079457
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f03f3c03f20cfc80fc3003c4c0f1000c3003000ff030cd
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 2627079457
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf20f34fcd033400d3034ccd03c73fc00c70fc00c00fc0ff30f1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c00fc03f0cfcf0f0030f0cff20fcb3f2000cfc3
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 5187079457
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f23034ccd3f373fc03c70fc00c00fc0ff30f1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cfcf0cfc3000f0030f0c00f
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 7747079457
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c03f203f0c000f003c400cd000c0303000ff030cd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14147079457
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033430cdc03c400cdc033703fc30ff33030000c0303000ff000f1
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003f300fc3fc3cff0c003f03f0f0fc300fcb03f230fc8cfc3
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 20547079457
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33403cd03ff000f103fc40ff00ffc003f0000c030f00cfc003fc
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc0fc3300fc03f203f343fcd03fc800ff
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 23107079457
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd33cb0f13034ccd0ff33fc00c00fcc3f00f1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff0f0f3c3cfc8ff2c00cfc3
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 67103457
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83c33f34f0d33340f230340f100343fc00c00fc00c430d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 102311457
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0f3c30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7f31f0c4f3103c4ffcfff3cfc03f0cfc0ff0c31
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3320fc8fcdf3343cdff37f0d0337c0dffc4c0d3c34ccd
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0cffef3f83fefffbf3e03f833e30fbc3e3cf8cfe
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1347119457
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0fc8ccd3f343c30fc43fc03c43f000c00f003f0c0d
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 2627119457
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0fc8fcd03c83c330340f10fc43fc00c00fc00c4ccd
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 7747119457
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3f343f20f0cc0d3c343fc00c00fc03c4ccd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 9027119457
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0fc8fcd03c83c33c340f130343fc00c00fc00c4ccd
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 11587119457
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f000cfcd0fc83c33c340f130340fc00c03300ff0ccd
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 14147119457
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40fc0ff00f133c03f000c0c3003c0ff0
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0c3c300fcfcd0334ccd0f343f2
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 20547119457
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0fc8ccd3f343c330340f10fc40fc00c00f00ff0f0d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 21827119457
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3f343f20f0cc0d3c343fc00c00fc03c4ccd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 23107119457
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3f23f340f20f0cc0d3c343fc00c00fc03c4ccd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 86335457
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc3c3c0cf3f3000c3c300cc3cf0
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c7ffc03f3cfc0ff3c31
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7c3d3fc7ff130f4f3d
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bccefff43f233383ce
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 89535457
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3c310ff0cfcf3f0ffcf0f0ff0ffc0cf000c3c30f3c00fc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3383c30fc8ffdfff4ccef3f7f3d33f433d30f7c3d3cf43fd
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 92735457
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f4cf1f3c4ff13cc7f31fff0c31f0c40f1
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30380320cc83f2f3f4ffd3cf7f3d33f7ffd
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c3ce3f3bfce0338cce0c38f0efc3bcce
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 118335457
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3103f3cfc00c3c30f0f03fc
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc8cfef3f8ffdf0f4cfdf3f7ffd
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 121535457
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f233fbcfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 124735457
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffcf0c40f103f3cfc00c3c30f0f03fc
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe0fc8cfef3f4ffdfff7cfe
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 86343457
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff133c7f3103c7cf10ff3f3c03f033c00c03303cf3c31
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c30f38ccef338fcefff7cfd3ff7f3df0f4f3d33f43f2
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 89543457
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433dffc7cf13fc4c3d03c4331fcc43fc00c00fcf0c4cf1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0c3ce333bcce3f3bffd03cbcfdfcf4cfd3ff43f2
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 92743457
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc40fc00c003c0cf03fc
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf7ff133c7cf13fc4c3d
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383323ff7ffd00c83f2
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fccefc380ce33383ce
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 118343457
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c4ffc00c00fc0ff3ffc
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3fbffd33f7cfd3ff43f2
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 121543457
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfef3fbffd0ff4ffd0fc8cfd30f7c3df0c403003f03fc03c7cfd
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 124743457
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c3100c00fc0ff00f1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfefff43f233f83fe
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 76751457
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2000cbc0320c3f400f1c03c730fd0c0c703fcf0ff3c03c000c0003c00ff33031
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f0cffc303f0f00c33c30f0fc3f033800cec033b000ef0fc8000e3c03800c3
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 86351457
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c4f0313fcc400f10f0f0033c000c00f300c0f003fc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c30ce0f33803ce00fc8f00e0f3c430fd0f3f4ff0e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 92751457
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33310fcc40ffc0c0c43c3100cf00f3c000c0003c030f003fc
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc833fd0fff400320ffc430fd0c3c43cf10cfc43cfd
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e3fc38fc0e0cc38f30e3c0380c0e00fc8000e0c0383c0e
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cffce0030c0cc300f38f3ce3c3380cce3f3380fce
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 102351457
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e03f0ff0fd00fc8f03e003c430fd000c3f03000ff0f0fd
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 121551457
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xfc300fc8f03e003c4003000ff030fd
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 124751457
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff20cff43ffd00fc800f1000c003fc03ff030fd
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc303ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 2627159457
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c830f2cc3c830fdc03f4c0fdcc3f700f1f00c400f130ff0003000ff303fc300c400fd
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cf30f3c33cf00f3f300f3c03f03cfcff0ccfc30ff0c0fc3c0fc8c3f2c3f0c300f
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 5187159457
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c400f1c03c4c0f1c0ff0c3fc000c3003000ff3c3fc
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfcb33f23cfc8c3f2cc3f403f2c0fcbc3f2
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cffc30003cf00ff3f0c3fc303f0f0fc333f0f3fc3
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf33f3fcfcf0ff3c0fcf00f3f03cf30f3f0fcf
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 11587159457
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c0fc30003c300f0c3f403f2000c003fc003c40003
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14147159457
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fff0fd00fc80fc3003c430fd000c3f03000ff0f0fd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 21827159457
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf03f00fc80fc3003c4003000ff030fd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 24387159457
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03f0cf03f0c3fc30fd000c003fc003c403f2
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 67175457
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f4ffd0fc80f100c00fc0ff0c3d
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 67183457
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc83c333f43fd3ff43f130f43fc00c00fc03c40fd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 5187199457
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c30fc8003003cc3d33f43fc00c00fc03c4ffd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 7747199457
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f233f4ffd0f0c0f130f40fc00c03300ff0f3d
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 9027199457
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fc8ffd03c83c33cf40f130f43fc00c00fc0cc4cfd
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 11587199457
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf0fc8cfd3ff43030fc43fc03c43f000c00f003f0c3d
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 15427199457
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0fc83c303c4c3d00c00fc0ff0cfd
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 20547199457
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f233f4ffd0f0c0f10fc40fc00c03f00ff0c3d
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 21827199457
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43f20f0c3f130f43fc00c00fc03c4cfd
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 23107199457
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0fc83c303c4c3d00c00fc0ff0cfd
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 24387199457
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0fc83c303c4c3d00c00fc0ff0cfd
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 9030247477
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338c0e3c380ce0fcb3f203cb0f233c8ff2
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c30f3b3ce3f38fc3
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21830247477
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc4c320fc70f133c73f1cff30fc0ff303c00c303003f00f1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3c33f0f0ff3f383cecf38c0ecfc8ff233383c3
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 73479477
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f2c03c4c00d00fc8c3fc000c003fcc0ff000f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0ccfc30ff0c0fc30c33b30cec000f0fc3
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 73495477
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30c3383cce00334cc0d30c3403f2033c403fc003c43c30000c0303000cc0c00d
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 73519477
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30fc00ff033fc0c0f0000c0c030003c003f0
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3343ff13003433f1003c430f100fc40ff1
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf380ff20c338cfcd00f34c3cd03f3403f2
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0f030fc0c030303f383fce0c00c3303
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 73543477
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f403f2c03c4003dc00f43031cc0c703fc000c003fc30ff000f1
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c0fc3c3f0ccfc33033830ce30fc800cec033b30ce
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 73575477
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f40ffc003c40ff103fc03ff0000c030f00cfc003fc
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c30ce0cf383fce33ff403f200ff4c3fd03ff40ff2
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 73583477
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f4c0fd03fc43ff1300f430f100fc40ffc000c003fc003c433f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce03f0c03ce0cf380fce00fc80ff230ff40ffd33ff430ce
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 9036647477
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f310ff33fc0cc733c03f303c00c003c0cf30fc
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc8f3203cb0f230c8332c3c4032c0cb332
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c203tll c203tlr
noncomputable def c203trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f0e033b0ce303830e3fc800ec03b30e
noncomputable def c203trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfc3033f0cf330c3c33f380c3c30f3c3
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203trl.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203trr.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 20556647477
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22677f6f059a99dfdbc182bc03bfba113800efee8d4e003bfba0000000328144f4fede7910cd3fb79e4d334fede7915ed000099c0000000060270d000099c0010019667353d3fb79e4
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x34c83fb7caa44e0fedf2aa0af0000a1e44e0000143808980038164320fedf2abda9800038257a80000e0a7050000382641477f6fe67051dfdbf986a60000e080000065382
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725590850497) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27a99dfd85e432003bd5da7a61dfd85e021877f61799a61dfd85e66a677f617b4cd3fb764e44f4fedd9380043fb764e6414001fcfa7050007f3e4334fedd93b53d3fb764e
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15ed00077cf82bc001f54e7a9f6f9d430227dbe750d9a9f6f9d439c34001df3c08676f9d436699dbe750d1380007d2bd4e003bd5d80000ca7403d4e0001f4ae7a676f9d43
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3627100861814) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3657231465642) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x77f5fdb80ef000e01940018000), (unpackWindows 21 3 5 0x415e57b5a9e913d4e1ad334866a7a9b3530227a9c1138699043213d319a6010c9c14c8280040000), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725590850497) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3627100861814) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3657231465642) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 21836647477
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f10ff33fc03c40fc00c003cc0f30fc
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb032cfc4ff100c8c32
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f3b3ce3f3b0cec038c0e0338cce
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc3330c3c3cf0c0ff
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 9039847477
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031c3f03fccff003c0cf00f000c03300fc00fc
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb3f130c8f3203c70f10cc73313cc43f1
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0f0ce3338fce3038f0e0fcb3f23fc80ce
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00f0f0f3c33f0c30f
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 15439847477
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc800cec03c403f2c0fc83031cc0c703fc000c003fc30ff000f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003f300fc3fc3cff0c003f03f0f0fc33033830cecc338cfc3
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 21839847477
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff23fc43f1cfc43f2c3c73fc03c70fc00c00fc0ff0cf1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff3f0f03fc3ff0030f0f3ce33383ce3f3b3c3
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 18006247477
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0ff3cffcf00f3c000c3c03000cf03f3c
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338f3f2fcfc803f23c3c7f0f10c3c833f2
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fff03f0c3fc0fc33cf3bf3cefc00cf03f
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 89455477
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c3303830d0fc8cce0fc43fc03c43f000c00f003f000d
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 89463477
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c330380f20fc8cce00340f10fc43fc00c00fc00c430d
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 89495477
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383c33038f0e333800d0c343fc00c00fc03c43f2
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 89503477
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c33c383f23038cce0c340f100343fc00c00fc00c40f2
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 89519477
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c33338c0e3c38fce0c340f100340fc00c03300ff03f2
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 89543477
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f133c4ff130c433100c00fc0ff0f31
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333383ce3f38f0e03c83f230380ce
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 89575477
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c33c383f23038cce00f40f10fc40fc00c00f00ff033d
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 89583477
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383c33038f0e333803d0cf43fc00c00fc03c43f2
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 89591477
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0f0cf0e0fc8c0e333803d0cf43fc00c00fc03c40f2
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 2655847477
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38c0e33383c303c80f10fc43fc00c00fc00c43f2
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 15455847477
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f103f03fc00c00f00fc0c31
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0c3c300fc3ce30380ce3338fce
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1382247477
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33032fc0cb00f1f0ff000f10c0c8f03c00ff3003c000c0003cf00f303fc
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033cf0cf3ff0c00cfc033c0fc3c3f0c30fec0fcbc3f2cc3fbcfc3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 5222247477
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcb00f1fc0c803f2c0ff3c3fc000c0f03c00ff000f1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cff3f0cffc3f003c0fc30c3fb30fec000f0fc3
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 7782247477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x226000e25800000653820000eb94e0800065d728144e39cb977000000032819c560000e080041f2e6cc022603bab10089e72eac40010eb96670000000018044e20001630004006599c00019cbae80004672e6cc
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2279ce5d5c0046739737022603e5d5d138e73972f0001729d00d138800772f00107ce5cdd13ae739cba9c579ce72e8086e739cba021a7ce72e913a8007cba021a03e72ea7159f39cba44ea7ce72e80000ca7403
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37016664214) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339c9f3901f3975f397000775ca01940018000), (unpackWindows 4 3 5 0x22689c40040000), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37016664214) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 11622247477
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6538200012cd4e080003259ad9445fb64979000000032818bd60000e0800b1d92cb0002db64b2c0004006589c00000000601117800058c00112cd62711179d925e4
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x41d926470011b64991c08880ec93f445e766d8bd117ed9b62f0222cdb24fc00066a74030000c932c8c088b2597d68bd603b372a2f5b36cdca0000329d00d117800762f
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36641453974) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdb36766d92ccb35db2476499b600ec000e01940018000), (unpackWindows 4 3 5 0x22288bc0040000), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36641453974) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 14182247477
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc03f20c3f80fc300ff000f1000c0f03cfc0f3f032
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 20582247477
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc0fc33c3fcf0fe00fc830fefc3f800f13cff3f3fc00ff000303c0f3f03c0cff3f032
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 105503477
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd30340f1f3c7ff100c7c3100c00fc0ff3f31
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0cc3e3cf8cfeff340f23c37f0df3343f2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 105511477
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfe3ff8c3eff343f23cfbc0df3c7ff1f0c403003f03fc03c7ccd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 105543477
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c333f83f230fbcfef3f40f1f0f43fc00c00fcf0c7ffd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 105575477
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c00fc33f0ffc
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f8ffefffbc3efff43f230f8cfe
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 105583477
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c00fc0ff00f1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfe3ff83f20ff4ffdfff4c3e
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 105591477
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3efff43f233f80f1f0f43fc00c00fcf0c7cfd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 7788647477
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8ff233cbc32fccbcf20ff3f3c03f033c00c03303cf00f1
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3c3333c3cf3ff8cfef3f8f3e30fbc3efcfbffe
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 20588647477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0c8ffc00c00fc0ff3ffc
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3c333fcffef0f8cfef3fbffe
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 7791847477
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc800f1033c4f0320f0f0033c000c00f300c0f003fc
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cff0f0c33c3ccf0f3f80fc30f3c803f20c3f8f00f
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 15471847477
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fcf0fefc3f80fc3003c403f2000c003fcfc0c430fe
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 20591847477
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f230f8cf1fff00f1f3c7cfc0ff00fc00c303033f0ffc
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe33fbcfe3ff83c3
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 118247477
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f8cfe3ff80f100c00fc0ff03f2
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 121463477
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c330f80f20fc8cfe03340f100343fc00c00fc00c43cd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 121471477
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30ff8ffe03f803e30f8cfe0f343f103343fc00c00fc03c43f2
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 121495477
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cf3e0fc8c3e33f80f103340fc00c03300ff03cd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 121503477
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c33cf83f230f8cfe0f340f103343fc00c00fc0cc40f2
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 121519477
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ff830330f83cd0fc8cfe0fc43fc03c43f000c00f003f00cd
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 121543477
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c00fc0ff00f1
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333fbcfe3ff83f20ff4ffdfff4c3e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 121551477
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 121575477
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e0ff43f233f80f10fc40fc00c03f00ff00fd
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 121583477
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c30fc8c3e33f83f103f43fc00c00fc03c43fd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 121591477
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 121599477
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 124647477
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c0fe33f83fe03c43f200c00fc0ff0c3e
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1369447497
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff333c03f30fcc3c33f000c3030ccc303c
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f233c4ff103c80f10cc73313cc70f1
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030f3b3ce300c0ce0fcb3f23fcb0ce
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3cc0f0f0f3c33f0cf0f
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1401447497
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc4cf103c70f10fc70fc0ff303c00c303003f33fc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf3f0cc0f0f3cc030f0c3fecfc8ff2cffb3c3
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 2627063497
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3343cdc0370f100340cdc0c73fc00c70fc00c00fc0ff00f1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333cfc3303c3cf0f0f3f23fc8cf203cb0f20fcb3c3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 2627079497
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c83cdcf340cd003700dc3340f100c70310ff003003f30fccff30f1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cf033c00f303cccfcf0c0030f0f3f233c83f23fc8fc3
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 2627095497
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300dcc370f1ccc40f1cfc40fc0ff033000c0c303cc3031
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf303cf0f333c3f23fcb3cdc3343cd33c83c3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 2627151497
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c803f2c00f4c03d0c0c800f1c03c703fc000c003fc30ff0003d
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c00cfc033cc0cf33f0c3fc330fc80fc3c3f0f3fc3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 2627175497
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f703103c43f13fc00fc00c0cf00fc03fc
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f333c3cf33c83f2c3f43fdcff43c3
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 2627191497
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f703100c00fc0ff00f1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3c333c83f23fc8c0f
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 3929447497
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff333c03f30fcc3c33f000c3030ccc303c
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ff1c0cb33203c70f10cc73313cc4cf1
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce300c0cec3383ce3fcb00e33c83f2cfcb30e
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3f0cc0f330c3c3cf0cf0f
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 3961447497
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcb0320fcb3f133c43f13fc40f10ff33fc03f0030c0c303cc3f30f1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cf303f3c33f0cccf330f3fe300f0fec0f80fe0ff83c3
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 5187047497
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0030fcb3f23fcb3fc03c70fc00c00fc0ff30f1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfc03cc0fcf0cfc3003c0cf
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 7750247497
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf0033cc0cf3003c000c0c030000f0c03c
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c700f10c3c4c3fcc03f003fcc0ff000f1
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c3003cc00f03cec0fc8c3f200f38c3ce
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33c300f0c33c3fc303f0f0fc333f0f3fc3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
