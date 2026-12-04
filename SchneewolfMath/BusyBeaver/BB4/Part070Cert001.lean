import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part070
noncomputable def c206M : Machine 4 := unpackMachine4 8493287587
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x308003e3c3c4fc313ccc4fcf13c0c4333c000c4303c0000003000f0f00c31
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3f33c00cf3f03cf30f3c33c3c330cccc33fe0c3f83cfe0c0ccf00f
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 21293287327
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310f33033cc0ff300f0c000000c0000c3030cc
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x308f3f13ffc4f0f13f0c4f3313fcc4fcf1
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc30330f0cc33fe030f830fe0f3f83ffe
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff3cffcff3f3c0fcfc3f3ccfcf0ff
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 21293287567
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bc3103083fc00000fc33f0031
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3f33fcc3303f8cfe0ff8c3f
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1069359247
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433100343cc00000c00330031
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3333ccc033030803e0cf8c33
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1069415247
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f40cc00000c00f003cc
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e0ff40c200f8c33
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1069439247
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0cc403d0cf43cc00003c00330031
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fccc33030803e0cf8f33
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 6189287287
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e00cc331030803e03303cc00000c00f00031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf33cc3f30cccf3303ccff3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1069287327
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc03103080cc00003000f3003e
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1069287347
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc33103083cc00000cc00c403e
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1069287367
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e00c40000330302
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1069287387
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf3303080310cc40cc00000c00f3003e
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1069319427
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0f00fc0ff00cc00003c00fc03cc0
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033030803e0cf8f0d3037c0d0c37f0d
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f3ccccf3303cccf3
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1069335427
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330034c0d0308c3c03f3c000000c0000f0031
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1069343427
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc0d030803e03f00310003c0030f000d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1069415427
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f40c200f80fc0003c0030f0031
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1069287527
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc0310cc40fc00003c00ff00c2
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 2349287547
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403130c4cf103f30fc0003000c0f33fc
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf30ccc0f333c0fe03083c200f83fe
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 4909287547
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c2330b0023fc4002030b0310fc70fc00000fc00c73f1
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303c0fec3f803ecf08fc2c0f83fe
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 3629287567
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c30803100000fcc3f3031
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03ecf08fc200f80fe
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 16429287567
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe30cc0c20f0803100000fcf0c403e
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1069287587
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33ccc33e30cccf303080310cc40fc00003c00ff003e
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1133295527
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e0f340c200f8c33
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 21613319207
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03343cd030803100000c00f00331
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fcff330ccf3333cc03f
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1133335207
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc3cd03080310000300033403e
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1133343207
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc3cd03083310000031033403e
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1133351207
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e033400000c4302
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 2413359207
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c0c43331033c4ccc000000c000303000031
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c03330c03c0cfe00f08003e003f83033
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15213359207
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30033003cc003c000000030003c000fc00
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc340c0d0f034000d000c400f1033c4300d
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00fe033f8003e0333400c200f080c3e
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0c3f0f0fc003f0f0cc03330cccc303f
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1133375527
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc03e03f43fd030833e
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1133415207
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc0fd0ff403100003c00cc40c2
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 2413431207
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c3c200f80fe30c40fd000300000c40c2
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 15213431207
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc3c200f80fe30f40fd0003c0000c40c2
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 2541287527
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 3821415207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f433d03f403100000c00f00331
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 8941287207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3ccccf33fcc03e0cf803100003000308c33
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 10221287207
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3ccccf33fcc03e0cf833100000310308c33
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 15341287527
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff303fcc33030803e0cf8f33
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 21741287207
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccf330ccf333fcc0c200f803100003c00cc433e
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 125415427
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc300f833e0cf433100f40c20cf0cc000f0f000000c000300031
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 125423427
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f100c40f13ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30ff80c300f80c20f080fe3ff7cfd0ff40fd30f7c3d33f7ffd
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 125295447
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3030803e03f803130c403c000300003f0c0d
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 125303447
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b03130c4c0d03f30fc000003cc0f0031
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3c3f80c300fb03e03fb0c3
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 125311447
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0080c230c4c0d000b0fc00c703c000003c03f3031
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c303fb0fe330803ec0f80c3
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 125319447
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b03130c4c0d03f30fc000003cc0f0031
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3c3fb00300fb03e03f80c3
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 125375447
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3030803e03f803130c403c0003c0003f0c3d
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 125391447
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2c008c3d000bc02c0c70fc00c703c000003c03f0c31
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0f0fe030f03ef30803e03fb0c3
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 2685287487
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308cc2c0c4c3103080fcc3f003c0003000c0f0031
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3303ccc30f0f3c3300c0c3c0f80fec3fb0c3
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 7805287487
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cc0300f80fe030c03130c403c000300003f00c2
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 20605287487
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fcc0300f80fe030c03130c403c000300003f00c2
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 7869383207
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3d000f4303d3cfc43f313fcc4fff10f0c4f031030c40031000000f000c0c4fc31
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf00f0c03cf0fff80cfe0f3f800c3003f8003e030f80cfd0fcf400fd0030830fe
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 14397415207
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00f833d030833e0cc4cc000c4f000000c00030003d
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 15677295207
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03f80c30f0cc0d0308031000300030c403e
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 15677375207
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03f80c30f0cc3d03080310003c0030c403e
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 8445287227
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0033003cc0003c03c000000030000300030c00
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310f030fc0c0c330f00cf3c00c00c0c030cc0c
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52992) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e3f0c400c20c308cc310c0c4f031030c43c31
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c30f300fcc30fe030f8cc3e003f800f3
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 4 3 2 0x3c3300), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52992) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 9725287227
noncomputable def c260tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c033c3c030030300cf000303c000003000030000c3c0
noncomputable def c260tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf31300c430313c0c43ccc0fc30ff0c0c3300031
noncomputable def c260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c260tll c260tlr
noncomputable def c260trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf8003e300f80f3e0c3080cc20fcc4ff31003083cc2
noncomputable def c260trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf033cc3cf300fcc00f30c3f80cfe0f3f830f3
noncomputable def c260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c260trl c260trr
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c260t⟩
theorem c260tll_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tll.values = true := by
  decide +kernel
theorem c260tlr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tlr.values = true := by
  decide +kernel
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c260tll c260tlr (by decide +kernel) c260tll_closed c260tlr_closed
theorem c260trl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260trl.values = true := by
  decide +kernel
theorem c260trr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260trr.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c260trl c260trr (by decide +kernel) c260trl_closed c260trr_closed
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 21245287227
noncomputable def c261tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc0f3f03c3c003f030fc0f000303c000003000030000c3c0
noncomputable def c261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c43ccc000c4c0310fc30ff0c0c030f00c33c3030cc
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c261tll c261tlr
noncomputable def c261trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03e03cf80cc20f308003e3fcc400c203cc4cf310fcc430c2
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0cf30f3cc03f30f3f800f3003f830fe033f830f3
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c261t⟩
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  decide +kernel
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 22525287227
noncomputable def c262tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c000a9344df000014a237c0000528f5f000014a238900005280000000040017c00005084e2400014a3d890000528
noncomputable def c262tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb8002c54c470ddf64d25ec377d934c7b0ddf64d009c377d934c470002a4d25ec000a934c7b0002a4d251c377d934
noncomputable def c262tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2550136875316) c262tllll c262tlllr
noncomputable def c262tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25ebb77dc54026eddf715251bb77dc54c46eddf71531eb800ac54946e002b15311b800ac5497ae002b15000bb77dc54
noncomputable def c262tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x312f6fadc6c0013beb71b3128efadc6cbe23beb71b312f014dc6c001205371b3128814dc6cbe2205371b2f8f014dc6c
noncomputable def c262tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3430529096788) c262tllrl c262tllrr
noncomputable def c262tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41741757524) c262tlll c262tllr
noncomputable def c262tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x238975bbf748df0a6efdd3d7c29bbf744e25d6efdd017c29bbf744e24a6efdd238929bbf74f624a6efdd137c29bbf74
noncomputable def c262tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x311c000a6c90000ddf4a0409c000a6c994700029b27d7c75bbf7405f1d6efdd137c75bbf748df1d6efdd00000002281
noncomputable def c262tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4228787191668) c262tlrll c262tlrlr
noncomputable def c262tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251b800a6e1c7b0ddf5b2400b800a6e1026e0029b8711c377d6c9c7b00029b2409c377d6c99470ddf5b265ec377d6c9
noncomputable def c262tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45302c46eddf5b865ebb77d6e1c7aeddf5b8409bb77d6e197ae0029b871eb800a6e1002eddf5b8651bb77d6e1
noncomputable def c262tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374636377825) c262tlrrl c262tlrrr
noncomputable def c262tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2605971449545) c262tlrl c262tlrr
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3268318780524) c262tll c262tlr
noncomputable def c262trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2517377dab6979c002aadb1e7000aab6025cddf6ada517000aab6000c000aa58003377da96025c002aadb117000aab6
noncomputable def c262trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6fadddebe22053777b12f014dddebe3c0537778004814ddde979cddf6adb1e7377dab60000053777b128814ddde
noncomputable def c262trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373486561974) c262trlll c262trllr
noncomputable def c262trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f8f014d762c4a20535d8af88814d762c4bc0535d8af8f6fadddec4a3beb777af88efadddec4bdbeb7778004814d762
noncomputable def c262trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29bbea70001d6ed20c0000055b9b0001bed6e6ef8f6fad762c4a3beb5d8af88efad762c4bdbeb5d8800029bb483
noncomputable def c262trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325061986) c262trlrl c262trlrr
noncomputable def c262trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325063646) c262trll c262trlr
noncomputable def c262trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x312f6fb5bbb0013bed6eef128efb5bbbbe23bed6eef12f0155bbb00120556eef1288155bbbbe220556eeef8f0155bbb
noncomputable def c262trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x238975bbec78df0a6efb1fd7c29bbec74e25d6efb1c17c29bbec74e24a6efb1e38929bbec7f624a6efb1d37c29bbec7
noncomputable def c262trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3268318813115) c262trrll c262trrlr
noncomputable def c262trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x137c29bb8fb8e24a6ee3efd8929bb8fb05f0a6ee3efd7c75bbec705f1d6efb1d37c75bbec78df1d6efb1d38929bb8fb
noncomputable def c262trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf5f1d6ee3ed37c75bb8fb8df1d6ee3efd8975bb8fbf5f0a6ee3ed38975bb8fb8e25d6ee3ec17c75bb8fb
noncomputable def c262trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438511442171) c262trrrl c262trrrr
noncomputable def c262trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4228787191495) c262trrl c262trrr
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123453095) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117068546) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6efbd6ed4ddefad029a00280010000), (unpackWindows 24 3 5 0xbe3d897b1ec4bd8f5f11be137c02f8c47128e009c63d797af88de51b8137002fec4a3892712be2389440048000), c262t⟩
theorem c262tllll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tllll.values = true := by
  decide +kernel
theorem c262tlllr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlllr.values = true := by
  decide +kernel
theorem c262tlll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2550136875316) c262tllll c262tlllr (by decide +kernel) c262tllll_closed c262tlllr_closed
theorem c262tllrl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tllrl.values = true := by
  decide +kernel
theorem c262tllrr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tllrr.values = true := by
  decide +kernel
theorem c262tllr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3430529096788) c262tllrl c262tllrr (by decide +kernel) c262tllrl_closed c262tllrr_closed
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41741757524) c262tlll c262tllr (by decide +kernel) c262tlll_closed c262tllr_closed
theorem c262tlrll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlrll.values = true := by
  decide +kernel
theorem c262tlrlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlrlr.values = true := by
  decide +kernel
theorem c262tlrl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4228787191668) c262tlrll c262tlrlr (by decide +kernel) c262tlrll_closed c262tlrlr_closed
theorem c262tlrrl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlrrl.values = true := by
  decide +kernel
theorem c262tlrrr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlrrr.values = true := by
  decide +kernel
theorem c262tlrr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374636377825) c262tlrrl c262tlrrr (by decide +kernel) c262tlrrl_closed c262tlrrr_closed
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2605971449545) c262tlrl c262tlrr (by decide +kernel) c262tlrl_closed c262tlrr_closed
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3268318780524) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trlll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trlll.values = true := by
  decide +kernel
theorem c262trllr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trllr.values = true := by
  decide +kernel
theorem c262trll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373486561974) c262trlll c262trllr (by decide +kernel) c262trlll_closed c262trllr_closed
theorem c262trlrl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trlrl.values = true := by
  decide +kernel
theorem c262trlrr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trlrr.values = true := by
  decide +kernel
theorem c262trlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325061986) c262trlrl c262trlrr (by decide +kernel) c262trlrl_closed c262trlrr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325063646) c262trll c262trlr (by decide +kernel) c262trll_closed c262trlr_closed
theorem c262trrll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trrll.values = true := by
  decide +kernel
theorem c262trrlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trrlr.values = true := by
  decide +kernel
theorem c262trrl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3268318813115) c262trrll c262trrlr (by decide +kernel) c262trrll_closed c262trrlr_closed
theorem c262trrrl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trrrl.values = true := by
  decide +kernel
theorem c262trrrr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trrrr.values = true := by
  decide +kernel
theorem c262trrr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438511442171) c262trrrl c262trrrr (by decide +kernel) c262trrrl_closed c262trrrr_closed
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4228787191495) c262trrl c262trrr (by decide +kernel) c262trrl_closed c262trrr_closed
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123453095) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117068546) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 765295287
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c400dc037c0c0000c003030031
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e330bcc200fb033
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 765335287
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033003ccc00d00308003e0c0300031000003000cc000000d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 765351287
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300800dc034002f0300310000c003033031
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3f30803e030b0c2330b03e
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 765415287
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc3000310c033300c0cc300cc00f30030c0000033000cc3033cc0
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3300cc00f3303cc0cc2000f8c33d300f4033d00308033e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 765431287
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c403dc0f7c0c0000c003030031
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e330bcc200fb033
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 765439287
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c403dc0f7c0c0000c003030031
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e330bcc200fb033
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 765335427
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d30340c200f0c3c0000c00f000031
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 765343427
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330340c200f80310003c0030f000d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 765351427
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0c200f80310003c0030f0c0d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 765415427
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f40c200f80fc0003c0030f0031
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 765423427
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f300f80fe0ffbffd03083fd33f7cfd3ff43c2
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 8445287447
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe03cc33e030803e33fbcf1f0c7f313cf00000c00c3c00c7ff1
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 9725287447
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe03cc33e030803e33fbcf10cc7f3100c400030f0f3cf0c7ff1
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 17405287447
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00f8cfe03cfc310000c3c00c40c2
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 21245287447
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c310cc4f3c00003c030f0031
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03cc33effc40c200f8cfe
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 765335487
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cc03ef0340c230cfc3c00c403c0003c0030f0c0d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 765343487
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303cfc0d030803e00c400d0003c0030f0c0d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 829295247
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33400c20c334300dcc034f0cd0c0c40031c00c4c00c00000c000f00333031
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfcfc0f300fcf33f3003ccc0fef03fb003ef0308003e003f8c0f3
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 829295267
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc00c43031cc0c7c00c00000c000300300031
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c2c000800c2c030bf0cd0c33730cd3c3340002
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f03f800f3c03cf00fe000fb003e003f8c0fe
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 829295287
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc00c43031cc0c7c00c00000c000300300031
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030b00c23030bf0cd0c33730cd3c33400c2
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3c00cc00f3c03ccc0fec00f800fec03fbc0fe
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 829295327
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f300f8ccd03080fe003403130c4c000003000c030c0d
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 829295347
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3030803e03f8c31303700c000300000c4ccd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 829295367
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0c3343031cc0c4300df0030003100000c000300330031
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0083002cc008f002c0008c0023c337f0cd0000bc002
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf00fe303fbc0fe000fb003ec0308c0c2f030800fe
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3c0fccc3f3303cfc0f300fcfc3f3
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 829295447
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33730310c03430cdf00f0003100000c000300f03031
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc03f30cfccf3f3303fbc0fe00308003e003f800f3
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 829295467
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0343031cc0c4300df00f0003100000c000300f30031
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c23000b3002003080002cc334f0cdfc3370002
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3303fbc0fe003cc00fef0308003ec00fb00fe
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccc3f3f03cc03f3c0fcfc3f3
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 829295527
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc703cccf003103030c00003000cc00cc0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc33e03f80f333340c2303430d3c3403e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 829295547
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c4c3133c70fc0003000c0f33fc
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc03e3334fcd03080fe
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 2109319207
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc200fb0c2f3340c23308c0df037031000003130c4ccd
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcf00f0fcf3f33fcf0f333cf03303fb0fe03cfcf3
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 8509319207
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc2030b0c23334c0df037ccd003703130c7c000000c0000c700d
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3fcfff30fcccf3f3cf3f303cc033c0cc0fe00fb03ec3fb0f3
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 14909319207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc2c308cc2f337c0d33340c2c034c3100340310000c00c0c4c0d
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcf03fcfcfcf30fccff3c3cf03303cf0fec0f80fe00cccf3
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 21309319207
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30bccd030bf0dcc34f0d3337c0d30c4c0d00c40003303cc0c0c430d
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3fcfff30fcccf3f3cf3f303cf0fec0cf03ef30803e03fb0f3
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 8509383207
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe03cc33e030803e33f8c3df3c7ff1f0c40000c00031fcc4f3d
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 21309383207
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c7c3100003c000c4331
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03cc33e3cf40c200f8cfe
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 829415427
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f40c200f80fc0003c0030f0031
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2237287247
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f800fef030800c230308003e0c0c40031c00c4c00c00000c000f00333031
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cfcc03ff3f30c03c30cfccfcc03f30cfccc0f3f03f800f3f03ccf3f3
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 2237287447
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fb303100308003ef00f0003100000c000300f03031
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c300f0c33cf0cf0cfccf3f3f03f800f300fcff3f3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 15037343207
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f030803e03cc00d0003c0000c4c0d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 15037351207
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03ccc0d0003c0000c40c2
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 21437287387
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf83310308ccc00000c00330031
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f333cfc3f
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part070
