import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def c891M : Machine 4 := unpackMachine4 21321508407
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3103cc400310cf0333c0300c73c00cfc0330000000030000f00003c0
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003fc300e030c83c320f038cf0d000c8cc0d00034c00d03c343032
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 23881508407
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd00034c00d303340031000003000cc000c031
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff003cc0ff3003fc300e0c0c8333200fc833ce
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 25161508407
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc00ff0c33830320c03800f330034c031000373000000003000000c40032
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 8527908407
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccb30f2cf0c80032cc0cb3332000343f00000c43c000000030000cc000c0d
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf33ccc00f33333cc033330cc300eccfcb3ff20f038c333
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 21327908407
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cb3c3203c340032cc0c83fc0000c43c000000030000cf00000d
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccff33ffccf33003ccc0ff0f038c033ccfcb3ff20c038cc33
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 854308647
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f33034032003803130c7c000000c0000f000d
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 870308407
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3e00c400d0000c00f000c0d
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 873508407
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80f300fbc0d00c8c3e0034c31f0c7c000000c0000c4c0d
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 22636708407
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83cd00c80310000c003c0000d
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcc3efccbcf2ffc8f3e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 22639908407
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f340310000c003c0000d
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf3200cbc320ccbcf2
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3303cfffe3cfbf3ef3fbc33
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 886308627
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03f0cc0f300c3c3c03f000000c00f0000c0
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03e30f8f3e0c34f0d0cc400d3034032
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 2182308407
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f3034032003803130c4c000003000f00000d
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 2185508407
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f3034032003803130c4c000003000f00000d
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 2188708407
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f3034032003803130c4c000003000f00000d
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 2191908407
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03ff033003cc30330003800333c0cc300d0c0c4000d3c0000000300003000000c40032
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 2198308407
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f3034032003803130c4c000003000f00000d
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 2201508407
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f3034032003803130c4c000003000f00000d
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 2204708407
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f3034032003803130c4c000003000f00000d
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 2207908407
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037c310034c0df00003100030003000c31
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f3003cc0f00ccc330038c0ef03bc33
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 2214308407
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f303403200f803130c4c000003000f00000d
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 2217508407
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f303403200f803130c4c000003000f00000d
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 2223908407
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c7c310037c0000030003000031
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc3303cfc3e00c803e30f8c33
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 2230308407
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30003103030c033033003c00c000003000f003f00
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c03200f80f3303430d0cc4f310034f0d
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 2239908407
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f303403200f803130c4c000003000f00000d
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 3459108407
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8032c0c8c32c0c400d0000c0000c700d
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0fc3cccf3f3cfc0f
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 11177508407
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc0d00c803e00c4c310000c00f00000d
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 14982308407
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200380f300c400d0000c00f000c0d
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 14985508407
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200380f300c400d0000c00f000c0d
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 14988708407
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200380f300c400d0000c00f000c0d
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 14991908407
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc303f3c0cc00330c0cff033000c8000d0c034f000000003000000c4000e
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 14998308407
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200380f300c400d0000c00f000c0d
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 15001508407
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200380f300c400d0000c00f000c0d
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 15004708407
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200380f300c400d0000c00f000c0d
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 15007908407
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe3037c0d00c80310000c00f00000d
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc33f03803330cc0f3
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 15014308407
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200f80f300c400d0000c00f000c0d
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 15017508407
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fcc0d00c803e00c4c310000c00f00000d
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 15023908407
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff0cc0f3f0f803e30f8c33f03400d3037c000000c0000c4032
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 15030308407
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310300cc0f300f000000c00f003f00
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00f80f330fcf0d0034c0d0c34032
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 15039908407
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200f80f300c400d0000c00f000c0d
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 16316708407
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd00034f00d3c3340031000003000fc000f031
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff003cc0ff30c0fc00fe00fc8303e0ccf80cfe
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 21379108587
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34ccc00c43310300cc00000c003c000cc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf300c833303ccc3f
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 23977508407
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00c803e03f8c310037c000000c0000c4c0d
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 2371108427
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3032003ccc00d00fc4000d000c800313003030cccc0000000c0000300000030c031
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 3651108427
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0c0c800f33003403f1000340032000c4c00c0c3303000000030000cc000c031
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 8771108427
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00c33030330000c030300ccc030c000f0003000000030000cc0033c00
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30033c003203034cc0d0c0c803f1000340c31000c4c031330c4c00d
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 10051108427
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0c0c33030c0c0c033300300330c000f0003000000030000cc0033c00
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30033c303200c340032030c8000d300340331300c4cc3100fc4cc0d
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 11331108427
noncomputable def c937tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c003c00cf00330000000300000c0030c00
noncomputable def c937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330cc0c30c333cc0c030330c0c3300c00c
noncomputable def c937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209664) c937tll c937tlr
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00f3033cc3c32000c8303200cc8cc0d00034c00d30cc40031300c4cc3100fc4c30d
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c937t⟩
theorem c937tll_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tll.values = true := by
  decide +kernel
theorem c937tlr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlr.values = true := by
  decide +kernel
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209664) c937tll c937tlr (by decide +kernel) c937tll_closed c937tlr_closed
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 21571108427
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3303030cc0cf033f0000f00c00ccf0030c000f0003000000030000cc0030f00
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003fc303203c340032030c8000d300340f31300c4cc3100fc4cc0d
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 22851108427
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0c0c800f33003403f1000340032000c4c00c0c3303000000030000cc000c031
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 25411108427
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd730052ad235cc000ab482eb0052ad20bae4552c3c2eb8054b0f0bae2952c3c2eb0002ad20002c647d240174f8cb070002aa47d240174a54b0700000000100000a000142005d0152c1c0175154b070002c9f5d24
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35c6c54a558d71aa529560ba6c54a558d71a05295635c6800a5582e9a0529560ba6a94a5580174a93f9535cc3e2ab482eb127c6d235cc454ab48d730a52ad20bac454ab482eb0f8aad20ba6800a558
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 802128440136) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5d01566e12eb9152a4d405d3e2a9352eb8a52a4d4bae014a9350174a52a4d405d454a935000127c64540003ea92810000002a4540000002281d71af8a9560ba6c9f1558000123a4a0405d014a935
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aa4f8eb000127d520c0002a4fa970000a91d20c002c5527ea0174a549fc800046474830000f8c8e0805d3e366e100000548e0805d45566e10174a559b84bae29566e12eb91559b84002a9527ea
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 802623416033) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 800673932632) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x127d5f19455252a4054a4f8aa4f7c5515294a5014a0015191d5238000), (unpackWindows 4 3 5 0x2eb802e80028000), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 802128440136) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trl.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trr.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 802623416033) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 800673932632) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 2371108447
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cfc03403230c80310fc400c0000c00333000d
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 3651108447
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033f00d00c8c3200c43f10000c00333000d
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 6211108447
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40031300c4300c000003000cc00030cc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c00f30003c303200034c00d000c80033
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 8771108447
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00cb00dcc34c320fc4ccc00c43000000c003c0000d
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 10051108447
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3203cf30dc03430d00c83f100c433133000003000f00333000d
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 11331108447
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30cb30d00c833200340310fc4f000000c00333300d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 12611108447
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0c0cc3330c0cf303300c0f0033c00000003000cc0033300
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc4c0f1033c4ccf1300c4cc310c3303ccc000c4c331
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3200cc83032cc0c83c3203334cccd30034cc0d30c340032
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccfccccc00f3cccc803330cccc0cf3
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 15171108447
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00ff000c8000d300343032300c430cc000c730000000030000c03003f1
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 21571108447
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc4ccc3f3003133003c00000c003c00fc0
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc323cc80f3c3373cdc03430dcc34032
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 22851108447
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303ff00d00c8c3200c43f10000c00333000d
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 24131108447
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d00c43f10034ccc0000c003c00fcc
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fc80f30fccc32c3373cd00c8f32
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 25411108447
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d00c43f10034ccc0000c003c00fcc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f30fccc32c3373cd00c8f32
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 1097508467
noncomputable def c953tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a06d28a9d5b34b4a2d756cd0002b5c7b24000000004000028000508000aa71ec92d288000528
noncomputable def c953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8da40029d163693aad8b92da40029d16369000a8b900000029c540003aad7152da4002a2e4b693aad8b9
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59675265) c953tll c953tlr
noncomputable def c953trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16d56bab2805b014eaca946c053ab2805b014e91e8da4eab5d14000014e382000156b8e0805b55ae91e
noncomputable def c953trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4a2d755b6ed28a9d56db000ad755b6c00035c7483946c053a55a51b55ae9560000a71d20c002a9d56db
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549958240970) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784161494853) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35d553ab56b80a73aad0014d71d4e38000), (unpackWindows 7 3 5 0x128d805b46d22da569440028000), c953t⟩
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tll.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlr.values = true := by
  decide +kernel
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59675265) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trl.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trr.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549958240970) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784161494853) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 1100708467
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1000c403f10cfc4f0cc0000030000c333f0cc
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cc00f3303ccc00e000340032c00cbc00e
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 1110308467
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30034032c0380310000c0033303f1
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 1113508467
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e03cc0320034c0d003803130c7c000000c0033303f1
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 1119908467
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc0f3c0380320ccb30e00340310fc4f000000c0033300cd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 1129508467
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3000f8c03ecc034000d0c0340032cc0c400310c0c4f0000000030000c33003f1
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 1142308467
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e03cc032003430dc0f8ccc00c4f000000c0033003f1
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1145508467
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c3333ccc3033c0c0000c003c00f0c
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff100340cdf3c43f100c40f133c4ff1
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb332c3cb3f200cb0320f34fcdff34332
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3c3fb3feccf8f3efcf80f3
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 1151908467
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd00c43f10034ccc0000c003c00fcc
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cf0fe0ccb03eccfb3fe
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 2371108487
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c3c40031fc03030cc300c4000c0c0303000000030000cc000f00c
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c00cf300cfc033003cc00320c0c8000dfc3c403f1300340033
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 3651108487
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a06928a9d7a34a4a2d75e8d0002b5c7a24000000004000028000508000aa71e8929288000528
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d240029d163493aed8b92d240029d16349000a8b900000029c540003aed7152d24002a2e4b493aed8b9
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59675265) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa71d20c05a5daebca946976baf2805a014ebca8d24ebb5d14000014e382000176b8e0a51a014ebca
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x946976ba57e928b5d76d39468053a57e928a9d76d30168053a47c05a5dae91f000aa75db4c002b5d76d3
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56390787) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775571822405) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35d753af76b80a73aed0014d71d4e38000), (unpackWindows 7 3 5 0x128d005a46922d2549440028000), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59675265) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56390787) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775571822405) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 4931108487
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1000c403f10cfc4f0cc0000030000c333f0cc
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003fc0f33003c00f3000340032c00c8c0f3
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 8771108487
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f003403203cc0310000c0033303f1
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 11331108487
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3c0cf03ccc320ccb00f00340310fc4f000000c003330032
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 12611108487
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f30f30cc0320cc80f300340310fc4f000000c0033300cd
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 15171108487
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c430cc000c430f10c030f00c000003000cc003f00c
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc033003ccc03f000c8303200fc4000d30034c033
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 21571108487
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc032003430d03ccccc00c4f000000c0033003f1
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 24131108487
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83f10034fcc0000c003330031
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f30fc8ff203cf03f
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 25411108487
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd00c43f10034ccc0000c003c00fcc
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcff30cc80f333cf03f
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1129508567
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c31f0c7c0c0000c00f000ccc
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330fbc3e0cf80320034c0df03403e
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1094308627
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f003130c7c0000030003003c3c
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0ef0380320034c0df03400e
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1100708627
noncomputable def c974tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3fc0f0f3f3c3c03f000000c00f003cc0
noncomputable def c974tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37c0d3c37f0d0fc400d3ff3ffc00c4c0d
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c974tll c974tlr
noncomputable def c974trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f20fcb3f20ccb332ff34032c0c80f2
noncomputable def c974trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fc380f3f03830e3c38cf3
noncomputable def c974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c974trl c974trr
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tll.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tlr.values = true := by
  decide +kernel
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974trl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974trl.values = true := by
  decide +kernel
theorem c974trr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974trr.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c974trl c974trr (by decide +kernel) c974trl_closed c974trr_closed
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1103908627
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c403103c4cf130f3c3c0000c00f000cfc
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0e00cf03300c800e0034c0df034c0e
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1110308627
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7c3c33f003c0000c00f000c3c
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0ef0380320034c0df03400e
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1113508627
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3303bc0e00c8c0df03400e0fc4cfc00c7c000000c00f0f000d
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 1116708627
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3303bc0e00c8c0df03400e0fc4cfc00c7c000000c00f0f000d
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 1126308627
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330fbc3e00c8c0df03403e0fc4cfc00c7c000000c00f0f000d
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 1129508627
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c3c0000c00f000cfc
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3ef0f80320034c0df03403e
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 1135908627
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3fc0f0f3f3c3c03f000000c00f003cc0
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337c0d3c37f0d0fc400d3ff3ffc00c4c0d
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3eff34032f3343cd3f34332
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33ccff33fcf8c33f0cc0f3
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 1142308627
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0cfc3cf0c3cf0f3f3c3303f000303c000000c003c03cc0
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80f300fbf0d00c8c3e0c34c0df0343f100c43310034f0d
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 1145508627
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd03c43f133f0f3cfcf003130f3f00f303c000000c003c03c3c
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3ef0f803e30f833e00c8ccdf337f0df034f0d0334332
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 1148708627
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0343f1fff00310034cfcf3f3c000000c00f0f0ffc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccffef3f83fefffbc3e03f803e03c83f230f8cfe
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1094308647
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30038c0ef03400d303403230c4cfc00c4c000003000f0003f1
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 1100708647
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd0037c0dfc34ffc00c4f000000c0033f03f1
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc0e3c380f3cccb0f200cb0320ccb3f2
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 1103908647
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4031f0c40f130f3c3c0000c00f000cfc
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0e00cf03300c800e0034c0df034c0e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 1110308647
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30038c0ef03400d303403230c4cfc00c7c000000c0000f03f1
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 1113508647
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0d00c8c0e00c43f10000c0033f000d
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 1116708647
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03cfc0d00c800e00c43f10000c0033f000d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 1126308647
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03cc0323037c0d00f80310fc7c000000c0033f000d
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 1129508647
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3ef0f80323037c0d00f83f130c7c3133f00003003c0000c400d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 1135908647
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f37f0d0037c0d3334ffc00c4f000000c0033f03f1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fccc0f3f3cc33e3cf8332ff3403230fbc33
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 1142308647
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4cfc00c43310300cc00000c003c000fc
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c803e30f8f0d3037c0d0c37f0d
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 1145508647
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80f300cbf0d033433200340310fc4f000000c0033f3c0d
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 1148708647
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d00c43f10034cfc0000c003c00ffc
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33cf80fe03cc3f2f337fcd00c8c3e
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 1094308667
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000cfc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0ef0380320034c0df03400e
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 1100708667
noncomputable def c998tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b6c9f75eecedb20037bb3d6c800deec000a7dd7bb3b6c8007eec000000004000028000508000aa81fa93d6c8007eec
noncomputable def c998tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2decd775eecf5b35dd7bb0bdcd775eeccf735dd7bb0002d775eec2f727dd7bb33dc9f75eecb7b27dd7bb3b6cd775eec
noncomputable def c998tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4221046316780) c998tllll c998tlllr
noncomputable def c998tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d6f6ebbcd9ee7bbaef367d9eeebbcd9edbdbaef36405eeebbcd9000103a4a040006ebb2810000002a056d9eeebbcd9
noncomputable def c998tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbdceebb775000bbaeddd7b6ceebb775f5b3baeddd6dec80fb775f5b203eddd4bdc80fb775cf7203eddd4002aabb775
noncomputable def c998tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4083575404405) c998tllrl c998tllrr
noncomputable def c998tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c998tlll c998tllr
noncomputable def c998tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33db6ebbcf9cf6c06ef3e6deb01bbcf92f6dbaef3e6deb00fbcf9b7b3baeddd4bdb00fbcf9cf6c03ef3e4bdb01bbcf9
noncomputable def c998tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2deb00006aaedbc0002c7bd6f0000b1e017a0542c78000576e916cf6c0000e0adeb000038200000540e0ad9e8000b1e
noncomputable def c998tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3155574897913) c998tlrll c998tlrlr
noncomputable def c998tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbd92abbaba0024aaeeaebb692abbabaf5a4aaeeaeb3d900fbabaeda403eeaebd6900fbaba2f6403eeaeade900fbaba
noncomputable def c998tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f6c002ab0b3d96ebbabab7a5baeeaebd696ebbabab7a4aaeeae80096ebbabaeda5baeeae8bd96ebbaba
noncomputable def c998tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3562988616378) c998tlrrl c998tlrrr
noncomputable def c998tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3134923475766) c998tlrl c998tlrr
noncomputable def c998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3563999442805) c998tll c998tlr
noncomputable def c998trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d9eaabbb56edbc03eed5bd6f00fbb56017aaaeed5bb9e80fbb56f5bc002ad5805e80fbb56b67a03eed5bd9e80fbb56
noncomputable def c998trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d6f6ebbb56ee7bbaeed5bd9eeebbb56edbdbaeed5805eeebbb56f67aaaeed5bb6f2abbb56f5bcaaeed5ad9eeebbb56
noncomputable def c998trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4097040956246) c998trlll c998trllr
noncomputable def c998trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbdb576e966f67a7dba59bb6f1f6e966f5bc7dba59ad9e9f6e966cf6c7dba59adeb1f6e966017a7dba59bb9e9f6e966
noncomputable def c998trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f6c001fdbbb6f576e966f5bd5dba59bb9ed76e966b7ad5dba59805ed76e966b67b5dba59bd9ed76e966
noncomputable def c998trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3563572357478) c998trlrl c998trlrr
noncomputable def c998trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 814734567782) c998trll c998trlr
noncomputable def c998trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33db5775f6ecf6c7dd7dbadeb1f75f6e2f6d5dd7dbadeb0155f6eb7ac001fdb8bdb0155f6ecf6c0557db8bdb1f75f6e
noncomputable def c998trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b6f1f75dcbb67a7dd772fb9e9f75dcbf67a7dd772edeb1f75dcb0000a81d20cbdb1f75dcbcf6c7dd772c05e9f75dcb
noncomputable def c998trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3155550494574) c998trrll c998trrlr
noncomputable def c998trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b6f5775dcbb67b5dd772fb9ed775dcbf67b5dd772edeb5775dcb00015dd772cbdb5775dcbcf6d5dd772c05ed775dcb
noncomputable def c998trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17a055776fb6f000dddbf5bc003776fb6f0007ddbb67a001f76fb9e8007ddbf67a001f76fd6f0007ddb
noncomputable def c998trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4221776125387) c998trrrl c998trrrr
noncomputable def c998trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4221717405131) c998trrl c998trrr
noncomputable def c998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3563480711022) c998trl c998trr
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4084245506902) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdd76aaec07dd7753eea05540a8000d0014a81c0038000), (unpackWindows 16 3 5 0xf5bddb7bd9ef73db67a02f6dece7b92f73eb67b6cdbd6cf6c5ed80028000), c998t⟩
theorem c998tllll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tllll.values = true := by
  decide +kernel
theorem c998tlllr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlllr.values = true := by
  decide +kernel
theorem c998tlll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4221046316780) c998tllll c998tlllr (by decide +kernel) c998tllll_closed c998tlllr_closed
theorem c998tllrl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tllrl.values = true := by
  decide +kernel
theorem c998tllrr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tllrr.values = true := by
  decide +kernel
theorem c998tllr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4083575404405) c998tllrl c998tllrr (by decide +kernel) c998tllrl_closed c998tllrr_closed
theorem c998tll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c998tlll c998tllr (by decide +kernel) c998tlll_closed c998tllr_closed
theorem c998tlrll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlrll.values = true := by
  decide +kernel
theorem c998tlrlr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlrlr.values = true := by
  decide +kernel
theorem c998tlrl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3155574897913) c998tlrll c998tlrlr (by decide +kernel) c998tlrll_closed c998tlrlr_closed
theorem c998tlrrl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlrrl.values = true := by
  decide +kernel
theorem c998tlrrr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlrrr.values = true := by
  decide +kernel
theorem c998tlrr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3562988616378) c998tlrrl c998tlrrr (by decide +kernel) c998tlrrl_closed c998tlrrr_closed
theorem c998tlr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3134923475766) c998tlrl c998tlrr (by decide +kernel) c998tlrl_closed c998tlrr_closed
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3563999442805) c998tll c998tlr (by decide +kernel) c998tll_closed c998tlr_closed
theorem c998trlll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trlll.values = true := by
  decide +kernel
theorem c998trllr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trllr.values = true := by
  decide +kernel
theorem c998trll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4097040956246) c998trlll c998trllr (by decide +kernel) c998trlll_closed c998trllr_closed
theorem c998trlrl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trlrl.values = true := by
  decide +kernel
theorem c998trlrr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trlrr.values = true := by
  decide +kernel
theorem c998trlr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3563572357478) c998trlrl c998trlrr (by decide +kernel) c998trlrl_closed c998trlrr_closed
theorem c998trl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 814734567782) c998trll c998trlr (by decide +kernel) c998trll_closed c998trlr_closed
theorem c998trrll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trrll.values = true := by
  decide +kernel
theorem c998trrlr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trrlr.values = true := by
  decide +kernel
theorem c998trrl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3155550494574) c998trrll c998trrlr (by decide +kernel) c998trrll_closed c998trrlr_closed
theorem c998trrrl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trrrl.values = true := by
  decide +kernel
theorem c998trrrr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trrrr.values = true := by
  decide +kernel
theorem c998trrr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4221776125387) c998trrrl c998trrrr (by decide +kernel) c998trrrl_closed c998trrrr_closed
theorem c998trr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4221717405131) c998trrl c998trrr (by decide +kernel) c998trrl_closed c998trrr_closed
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3563480711022) c998trl c998trr (by decide +kernel) c998trl_closed c998trr_closed
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4084245506902) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 1113508667
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e03ccc0d00c800e00c43f10000c0033f000d
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 1116708667
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e03cc0320038c0e00c43f10000c0033f000d
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 1126308667
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80f300fbc0d00c8c3e00340310fc7c000000c0033f0c0d
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 1129508667
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3ef0f80323037c0d00f83f130c7c3133f00003003c0000c400d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 1135908667
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e000c80f320ff3433cd03f34ffcd00034003100fc430fc0000030000f3f0f0cd
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff3fcfcc33f33cfcc3ff3033cc00f33c3ccff3e03cf83f3efc0ccfcf3
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1142308667
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30034032f0f80310000c0033f03f1
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1148708667
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83f10034ffc0000c0033f0031
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cc3fef0f8cfef3f8ffe
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 3651108687
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x37c03100fc430fc000003000cc0000031
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf00f0033cf032f003400320c0c800f3
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 21571108687
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f003403203cc0310000c0033f03f1
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 25411108687
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc0320fc400d3ff00003000cfc00c40f3
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 1129508767
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10034c31f0c4cf1f0f0cfc0000c00f000031
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe03cc33e33fbcfe00f8c3ef034ccd00cbc3e
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part042
