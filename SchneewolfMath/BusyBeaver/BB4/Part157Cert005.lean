import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c587M : Machine 4 := unpackMachine4 1086589177
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd03f34300d003c40ff13033433fc03ff033f0000c3303003fc03ffc
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff333ff8c0f30cfcc03fe30ffb003e300c80ff2303f80ffe
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1086589197
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f340ff10c034c0cd03fc00ffc000c330300cfc000f1
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcccffe303cc33f300ff8c3fe300cb003e303f80ffe
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1150588817
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccd03370cdf337ff1cfc4ff1c3c403030c00f10fc4c0d
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cf0f333cc3f3cffb0fe0ffb03ec0c803e03f80f3
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1214588837
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f13034ccc00c0c30c033ccc
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03e03ccff2c0c83f2cfcbff2
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1214588857
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c700d3037ccc00c0c3033300f1
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffc803e03cf3f200cb0320fc8ff2
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1214588937
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd003c4300d0f034f3cc0fc30f0cc3f330ffcc
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30f833f20ffcb003e330c8c33230f34cfcd300c8cf32
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303ccccf330fcf03fec3cfb00fec33fb0ffe
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1214588957
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730d003700d3037ccc03c4c0c00c0c3033330f1
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3cfc8ff200f80f2c3c803203370cdc0c83f2
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1214589057
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4c0df037cfc00c0c3033f00f1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03e03ccff2c0c83f2cfcbff2
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1214589137
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033433cd003c40ff10c03433fc03ff00ff0000c330303c3f03ffc
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff333ff8c0f30cfccc0fe30ff80ff2300c833f2c00f80ffe
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1214589157
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf34fcdc334c0d03343cd03c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcf0f3cff80f30fcc0fec3f8ff20fcb3f200f83fe
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 3838588817
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd0f370f100c0c3003c4c0d
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfccff30f3f0f303f83fe03cc3f3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 16638588817
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303200fb0cd3334fcdc3c4c0d00c0c3003c40cd
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ffc3cccf3c3fb3fe03cc3f3
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 21758588817
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0c034c0cd0cf3400f1000c3303003fc00ff1
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc33f30ffcccffec00f8c0fe30ff8c0f3
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 23038588817
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcdff343cdc334ccdf3373cd
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3cc3fec0f80fec3fb3fe
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 386268897
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0df3c4c0dc0c80f1c3c400c00c3030c030cf1
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 437468937
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0cf0f3c03f0f0c00f000c303030c30f0
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1ffc000cc0330f1
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdffc4c0df0370cd
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecffb03eff3703200f80fe
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 415068977
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330033c00c3032000380003003c4300d000c0c00c0c030c032
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 437468977
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c03430cd00fc4300c003c40ff10ffc033f003fc030f0000c000f000fc0c00c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00cf00303ff803fe30ff8cffe003f8003e300f8c03203f343fcd0c0c8c0fe
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 386268997
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003300c800030c00c00f1000c0000c30030300d
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 437469037
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f1ffc003cc0f30f1
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ccd30340cdc337ccd
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fec0c803ec0fb0fe
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 389469137
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf000f30f000c00f033c303c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc338c03c0cb00e033b3cd3f37ccd3034ccd0f37fcd
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 392669137
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4c31f0c70f1c0f3cf000f30f000c00f033c0031
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc338c03c038032c0c80ce3f343cdcf34ccd0034c0df337fcd
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 395869137
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf000f30f000c00f033c303c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce300f00ec0c800e0338fcdff343cd3337ccdcf34032
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 408669137
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c403cc0f0cf000c00f0c3c3cf0
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7f310cc73313cc40f1
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c610tll c610tlr
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0cec33b0323f37fcdc0383cd3337ccd30373f13fc7ff1f0373cd
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 411869137
noncomputable def c611tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf0333c330f03c3c00cf003f0300f00cf0000c030f00f3c0303c
noncomputable def c611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd300c830cd0f33403cd03fc4300d033f000f100fc43c0d
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c611tll c611tlr
noncomputable def c611trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3338ccce30c3800ce303383332300380332330c83c3230cc8cc0e
noncomputable def c611trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc33f30f30c33c30c3cc3ccc0cf3033c00f3c033f00c30c3
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c611t⟩
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tll.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlr.values = true := by
  decide +kernel
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trl.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trr.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 415069137
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0d00f34c33c003c4300d0f3c0c03c000c00c300c3c0cc3c
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30c0303ccc0f30c30333b3003330c8c3320033b3c03
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 421469137
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73fc3ff00f1c3f0cfcc0f0c3c03f03fc
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cd30340cdcfc4ff1ffc70cd
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecffb03eff3703200f80fe
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 424669137
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f130c7c31c3c7cf000f30f000c00f033c303c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe300f03eff3703203f83cdcf34ccdffc4c0df334fcd
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 427869137
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1fff00f1c3c43fccff0cfc03f30fcf3f0ffc
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cb03eff3703230c83cdcf34ccdffc4c0df334fcd
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 437469137
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1c3c43f1c0f3ff000f00f1cfc3cf00fc30f000c00f033c0ff0
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb032c0fb0fe3f343cdcf34ccdffc4c0df337fcd
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 440669137
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f1c0f3cf000f30f000c00f033c00f1
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe300f03eff3703203f83cdcf34ccd3037c0df334fcd
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 386269157
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032300fcf13037c0d03c70f100c003cc0f0cf1
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1666269177
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c703c00c303000f00f1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 2946269177
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c003cc0f0c31
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 4226269177
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0cb0f1303703c00c003c03c40f2
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 9346269177
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303f0f2c0c80f233c8c0d003700d03c403000f303cc3c4032
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 11906269177
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3c03c0003cc00c000f0c034c032000c0c03c003c430f2
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 15746269177
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f300cc3f33c80f2c3cbcf230340f1c3c703c00c003cf0c7032
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 24706269177
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcb3003033c8c0320c3c8c3f20c03400f1033c4c03c000c00f3003cf03f0d
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfffcfffcc3ffcf3fc03ffccffc30ffcc3fcf03f03f0c3fc30fcfc0cff
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 2946269197
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c4300d303c7f031003c40cf1cc0c4c33c300c4c03c000c0033000cf0f031
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300fccc3c3cc3cc30c0cc3cf30cccf2cc00cc0320cc37330d303c830c3
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 4226269197
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80cf10c034330d00cf0c33c000c00330300f000f1
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f30f3cc3cc03f30c3333cb30030c30c0cc3
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 8066269197
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c83c0d033c4300d0cc34033c30cf0c03c000c00330330f000f1
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0fccc3f3cc30330c3cc3cc03f33030c30f3003303c8ccf2cf00f30c3
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 11906269197
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c8cc3230cc8330d0c0343c0d300c800f100cf0c33c300f0003000cc0003c330f00cf1
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330f3303f3c0f3003c3cc3cf30f300fcc30c00c30c30f3c030c00f3003ccc0c0cc3
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 15746269197
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf0f0310ccf3333c3ccf0033c30cf0c03c000c00330f00f3c33c
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30d300c8330dccc34f30d3f3c4300d003c4f0f1033c7f00d
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30f30c33c30ff0c3f33cb3003303cbc0f2333c830c3
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3ffccff0f3ff3cffcccfc0cff3f30ffcc3cc0fcccff
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 18306269197
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c8c032303c8300d003c40cf10cc34333c00cf0c33c0c0f0003000cc0c03ccc0f3333c
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333fcc0ff033ff333fcc0fc333f003fcfcc30f30f3cc33c30cf0030c30f30c30330c303f
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 20866269197
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0320cc343f0d033c4cffc003c4300d333f00f3c303f0c03c000c0033000cf0c3fc
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffcf3ff33ffcfcff303fcccff30ff0cf0c30c30330ccff2333c8c3f2cc00c3fc3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 24706269197
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff2333c8c3f2300c8330d0fc34c0f2033c40f3c003c4c03c000c0033000cf0300d
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33c30c30c0cc30ff0cc0ff
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 533468817
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c7c3000c303030c00f1
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c00ec03bccd03370cd3337032
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 543068817
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00cc00e0000c3003000c8c032000c000f10c034000e
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 565468817
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7ff003c43f1cfc3cf00fc30f000c00f033c0ff0
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c03c3fb03e03f83fec0c8fcdff343cd3337ccdcf3403e
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1851868817
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f3c4c0df0370f100c303003c4cf1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303c03ec3c8cf2f3cb03e
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 14651868817
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ccdf3370f100c3c3003c4c0d
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fc03ec3c8cf2f3cb03e
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 575068817
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30c033ecc00c30c3300c80332000c000f10c034c03e
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 8261468817
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0c00f100c303030c30f1
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc038c03003f032c334ccdf33400e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 8264668817
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c3103c70f1f0c003100c303030c0c31
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c00ec038c033337ccdf0340cdc337032
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 8267868817
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0c00f100c303030c30f1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f00e300c00f00cb032c334ccdf33400e
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 8271068817
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c000e0000f30030c03400cd000c03030003c4c032
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8277468817
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0c00f100c303030c30f1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc038c03003f032c334ccdf33400e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 8280668817
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c40f1c3c4031c0c4c3000c3030f0c0c31
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c00ec038c033337ccdf0340cdc337032
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 8283868817
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f000383003cc00c00cd000c800f1000c030300c034c032
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 8287068817
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c000e0000f30030c03400cd000c03030003c4c032
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 8293468817
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0c00f100c303030c30f1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0f8c03003f032c334ccdf33403e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 8296668817
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130340f1c3c4cf1f0c0c3100c303030c3c31
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03e300c00ff33703203370cd333403e
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 8303068817
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0c00f100c303030c30f1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0f8c03003f032c334ccdf33403e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 8309468817
noncomputable def c651tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0cf0f3c03f0f0c00f000c303030c30f0
noncomputable def c651tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1ffc00f1c3c7cf1
noncomputable def c651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c651tll c651tlr
noncomputable def c651trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccdf0340cdc337ccd
noncomputable def c651trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8c03003f0fe00fb03e03f83fe
noncomputable def c651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c651trl c651trr
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tll_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tll.values = true := by
  decide +kernel
theorem c651tlr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tlr.values = true := by
  decide +kernel
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c651tll c651tlr (by decide +kernel) c651tll_closed c651tlr_closed
theorem c651trl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651trl.values = true := by
  decide +kernel
theorem c651trr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651trr.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c651trl c651trr (by decide +kernel) c651trl_closed c651trr_closed
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 8312668817
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0c00f100c303030c30f1
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0f8c03003f032c334ccdf33403e
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 8319068817
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc332000f800cd300c8cc32003c4300d000c030300f0c03c0d
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0f30c3c00c3cc30cc00fcf00c03030000f30030300f3303
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 10837468817
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f30033c00cc00f300c83032000c000f10c034000e
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 10869468817
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f3433cd0c03403f103fc430cd0ffc033f003fc030f0000c000f000fc000f1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003c300fcc00c0ffe33ff8f00300ff800fe303f8003e300c83032300f8c3fe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 14709468817
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034ff1ffc43f1ffc00f1c3c73f1
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcdff343cdc334ccdf3373cd
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc3fec0f80fec3fb3fe
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 21064668817
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc40f1c3c73f130c7cf000c70f000c00f033c3c31
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc33b00e0338c0300c8fcdff343cd3337ccdcf37032
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 21067868817
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d3334ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0cec0380ce300c032c0c8fcd0f373cdff3400e
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 21071068817
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34300d0c33400f1000c000f00c3c003f1
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ff3003000fcc0033003800cec000c3003
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 21080668817
noncomputable def c660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4c31f0c4cf000c00f0c3c3cf0
noncomputable def c660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f13cc7f3103c4cf1
noncomputable def c660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c660tll c660tlr
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fc0cec0cb00ec338fcd0f373cd3337ff13037c0df337fcd
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tll_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tll.values = true := by
  decide +kernel
theorem c660tlr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tlr.values = true := by
  decide +kernel
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c660tll c660tlr (by decide +kernel) c660tll_closed c660tlr_closed
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 21087068817
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3320033803cd300c8cc32003c4300d000c030f00f3c03c0d
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f30cff30c3cf30cc03fcf00c03030000f30030300f3303
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 21096668817
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf030c70f000c00f033c3c31
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0fec0f80fe300cfcdff343cd3337ccdcf37032
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 21109468817
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7ff003c43f1cfc3cf00fc30f000c00f033c0ff0
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300c03f0ff80fec3fb3fec0c8fcdff343cd3337ccdcf3703e
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 21112668817
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc7cf10fc4ff1c3c7cf003c70f000c00f033c0cf1
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0fec0f80fe300cfcdff343cd3337ccdcf37032
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 21119068817
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf32003f803cd300c8cc32003c4300d000c030f00f3c03c0d
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cfc03c3ccf0cc03fcf00c0f030000f30030300f3f03
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 22338268817
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffc0dc0c8c0333c7cf100c00f1c3c4c0d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 757468817
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f13fc03f0cfc0cf000c3c30f3c3ff0
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fec0f80fe0ff8fcdff343cd3337ccdcf37032
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 767069137
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3c33f33f000c3c300fc0ff0
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfeff37032c0fb3cd3337ccd0f34fcd
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf30ffb3fe30cfcf3
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 1039068877
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33003b00e00cfccdffc4c0d3337032
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 1055068877
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c0cc33330c3cc033c03cf0000c000f00c3c000cc
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0038cc3230cc8000e0f33403cd0c0343c0d0c334c032
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00ce0333b0ccec0c38c30e0303b0c0e3303800ce
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3ccc333ccccf30f30f0cf3c330c0cf3033330cc0333
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 1077468877
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f103330ccc3c4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0feff373cd3f37ccd3034ccd0f37032
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 1087068877
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f330cc0f333cc3fc3ff000c03f0cfc00cc
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdffc4c0d33373f103c70f10fc4ff1
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cf34fcdff3403e
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 8706268897
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003fc0df3c4c0dc0c80f1c3c40cc00c3030c330cf1
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 1029468937
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc400f1c03c4c0f1cccc000f0000c300300ccc0c0cc
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccc00e00c3b030ec3334cccdcc03430cd03334c032
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1032668937
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303303334c03200c3800f1000c0333030330300d
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 1045468937
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd300c8300d33f3000f10f034c0cc333303330000c00c300fcc0c3cc
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0cc030e30cc8cf3203c3b3333
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 1048668937
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc400f10ccc4fc31ff0c4f331030c4c0ccf0330f330000c03330fccc03c31
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30ecc0cc030e300cbc03230c383ccd3f337f00dfc3c4300d03337fccd
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1061468937
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fb3033300c80ccd00f34033e003c4300c3033030f0000c0333000030300d
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1064668937
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc034f00dc03c430f1cc3c4c0ccf03333330000c033303ccc000f1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ecc0cfc03200cfb033e0f3373ccdc3334cccdf3334c032
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1077468937
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f00cfc00cf0000c033300c3c03cf0
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33430cd033340ff13033000f100fc4300d
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c680tll c680tlr
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cc0ffe33ff803fe033f8ccfe30ff800fe00cf8c33e300c833cd03f343fcd300f8c0fe
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 1026268957
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f037032f3c70f133c4c0dfcc73313cc70cc00c00cc0cc40f1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 1029468977
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdcfc4c0dc3c4fcc03c43f10f300ccc3303f000c00f000333cc
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff330cf0cecf38cf30c38f32c03833200cb032cccb30e
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1032668977
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7fcc00c4c310f333cc00c00ccc330fcc
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccd0f3400dc3c43f1cfc4c0d
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3b00e0c3b30e3ccbf32c0c8332ccc800e
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3ce033b0ce0f38c33
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1045468977
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8cc32003c4300d0f03433cc33f30c0cc000c00c30333303fcc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffccfff33f3cf33f33cfcf3c33cfccc0f0e33cc83f32cc0ccf0f3
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1048668977
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40c310fcc4f031000c0c0cc0cf33f031
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cc0f0ecc0cc33320c037f0cd300cbc00e
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3300), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1055068977
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3033cc03f30cfcc30330cccc000c000f00033003cc
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc8cc3200cc833320c3343ccd00fc4300d0f034c032
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0cf3033030cc3c3303c38cf0e0fcc8c00e330383033
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf3f30ffcf3ff33f3cc33f30c3ccf0f30f3cf33f3
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1064668977
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313f33fcc30c43cc00c00ccc3333cc
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d3334ff1c3c4cf1f3c7ff1
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333efccb03e0cfb332ff370320cc8f32
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33fcfb0fecff8cf3
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 1077468977
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0cfc00ff00ffc03cf0000c030f0033c003f0
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf343ccd00f34300d003c403f103fc430cd
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8cf3e003f8c03e0ff34c0320ccc80f3e
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cf30333c3cc0ffe333f803fe30ff8cffe
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 1087068977
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c833320c03433cd0ff340fcc003c4c0cc000c003f00cf300ff1
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffccf0f3033ccfcf330ff8cffe03cf8c0fe333fb3033
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1029468997
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c3f13333000f1303c70cf03033300f0000c30030033c00ccc
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf333330c3b303300ccf3ccd300cb30cdcc03430cd0f334c00e
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 2) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 2) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 2) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 1045468997
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc03330cccc30f300cf0000c030300f0c0c0cc
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c83ccd300c800cd00fc4300d0f03430cd
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3330c38cf0ecc0cc0c0e33cc8000e30038cc0e
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf3cf3ccfcf3f330cccf33330fccf30f3
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
