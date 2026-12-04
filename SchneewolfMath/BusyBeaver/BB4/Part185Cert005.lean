import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c781M : Machine 4 := unpackMachine4 16915367397
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc0033300cc303330f30000c0c03003cc0cf30
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002c33c4ccf10f3c430f13333000f1c03c40cf1
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199884) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330300c0f030330c0c03cec0f08c3c20cf0b03ce
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3f000ff003f03cff0cc3c030cc0c30330cccc3
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199884) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 16931367397
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf08c02c3c4cf1330b0cc333300c00c303003300f1
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff0c33c0c0c300fcc030c0c0030ffb3fec00f303
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 16947367397
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cf10fc4c0203303cc00c30300fc00f1
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0c03f03fc30333f83fe3ff80c3
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 9664279397
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3df0300cc00c3c3033c00f1
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccf3303fc0f30cfc33f3f43fd0f08333
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 4620967397
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc0ce0f383330f08cf10008c3100c00cc03c400e
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 5900967397
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f380330ccccf10f08c3100c00cc03c40ce
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 17420967397
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08c0233c7cf10f08c3103c40cc00c3030c3330f1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffccccf3300fcfcec0cc3ce033b0cecf38333
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 18700967397
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333bcce3f083c2cf0bfc233c40f1c3c70cc00c00ccf0c7cf1
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03f3ccff3330ffc330ccffcecf38fce30cf333
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 4652967397
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0b03ecf0b0020f08fc233c40f1c3c70cc00c00ccf0c7cf1
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff33ccccf33f03fffe30cf3fef3f83fe3ff8333
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 5932967397
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb0fe3f083c2cf0bfc233c40f1c3c70cc00c00cc30c7cf1
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f3ccff33303f0330ccfffecff8ffe00cf333
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 17452967397
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf1f0083c2f0c40f100c30300330cf1
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0ccfc3f33ffffef3f83fe3ffbc33
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 18732967397
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc33f3f83fe0ccccf10f0bc3100c00cc03c4cfe
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 828983397
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d3003430f1003c700f1cc3c43031000c7003100330003000033000cc03333031
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f0803c2c0f08c0c20030b00c2f0308f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ccf033330ccfc033c00ccc03300ccfc3fec0ff8c3fef03f800fec03f8c0fe00ff80033
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 838615397
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3c0f0f33c03330000c3c03000cc03f30
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f13c3c400cc30030c30c33c300ccc
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc08cfcd3c008cccd3ffc4c0cd03334c3cd
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc30330f0cc33ce0c3083cc200f083fce
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 851367397
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4f0f1003300f0c33c300cccf3fc3c3f033fc00f30000c3c03030fc0c00c
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc03330c0cc0fce0ff380c3300f0830c20f3083f023ffc4f0023fc0833ce
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 854615397
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f100330cc0c33c300cccf3fc3cf30f0fc00c30000c3c030f30c0c00c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3300ccc3fce00f0833ce0c0ccff020c308f0023ffc40f0d3f0083cc2
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 854639397
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f10ffc400cc03cc400f133fc0c00c000c3c03030fc00f0c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0fce0c0cc0c330330803c23c0083f020c30833ce
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 854695397
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x12c9de7c86c056ac9de7c86c0012c00e7c86c000069f36371400000bcf9bc54056ac00e7c86c002acbcf9b50c002ac0000050c002ac1cf9b50c000001cf9b1800000000000180056ac0000018000000bcf9b1800000600003714
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1359de779b1056b59de779b10013500e779b1000009de7cda5002b5000039b1056b500e779b1ad6acbcef3bf00000000003281ad6ac1cef3bf0ad6ac00073bf0026ac1cef3bf0026acbcef3bf0000009f363281
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42520176704496) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1500073e56000091cef3e56001359de7c6420013500e7c642056b500e7c642056b59de7c642000150000363a002b51cf9b62a002b5bcf9b62a00000e6c65302000159de7cdd50000000065302002b50000062a000159f36363a
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x9bcf90ab3002b5bcf90ab3000091cf90ab3000150000aab3000159f36aab3002b51cf90ab3000009f378483000000006ea9b000091cf9b66200009bcef3e56002b5bcef3e5600009bcf9b66200000e6c6ea9b
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2976897777238) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 15191509) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x9de7c00e7cbcf9b1cf9b9de7700e77bcef31cef3000739f3630000300000), (unpackWindows 6 4 5 0x56b5002b500135000150000900000), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 3) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 3) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 3) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42520176704496) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 3) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 3) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 3) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2976897777238) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 3) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 15191509) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 854719397
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33033cff030033cf30000c3c030f30c3c3f0
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f4fff1000f4f0f1003300ccc003c4fcf1
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c799tll c799tlr
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc0333003cc30330cf383fce0f0cc3c0e00f08300e0c308f0023f008ff020f3083f0e
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 8540967397
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3300c3033c0cc3c33f000c3030ccc000c
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008ff1ffc4c0203c4cf1c3303cccf33cf1
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3ce3f3bfce0f08fc2fc08cc2f30bfc2
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccc00ff0cc3333cccc0f
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 21340967397
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccfc300ccc300f000c3030ccc30f0
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff133c7cf10fc73cc3333ccc0f300f1
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3f0bfc20f3bcc2f00bf0233083c2
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3330cfc330ccff33
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 22620967397
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1033c400cc0333000f1f3fc0c00c000c3c030f0fc0cf0c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33303cfc3fce0c0cc3c330f30803c23c008ff020c30833ce
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 8547367397
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c033300c3033c0cc3c33f000c3030ccc000c
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc40f133c7cf1cf30fcc3333ccc0f33fcc
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8fc2ff083fe330bcc2f008f02fc083c2
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ccff3330cfc330ccc00f
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 21347367397
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33300ccc300cc03c30f000c3030ccc33f0
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4fccf3303cccf33fcc
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0f08fc2ff08cc2ffc7c02fc0bcc2
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccc33f3cfc333fff8c33f0ccf33
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 25187367397
noncomputable def c805tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c030cc0cf0fc3cff030033cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c805tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc003c40ccc3f330f3cc3fc3000cc30c30f30c33c30f0cc
noncomputable def c805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c805tll c805tlr
noncomputable def c805trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f83cfe0c3083cc200f08fc023cc08fff13f3c4f3f13c008ff02
noncomputable def c805trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc3c3f0ccfc3f3f00ccc03f30fff830330f0cc303f
noncomputable def c805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c805trl c805trr
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c805t⟩
theorem c805tll_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tll.values = true := by
  decide +kernel
theorem c805tlr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tlr.values = true := by
  decide +kernel
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c805tll c805tlr (by decide +kernel) c805tll_closed c805tlr_closed
theorem c805trl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trl.values = true := by
  decide +kernel
theorem c805trr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trr.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c805trl c805trr (by decide +kernel) c805trl_closed c805trr_closed
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 8556967397
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccc3300c3033c0cc3c33f000c3030ccc000c
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13008cf1f3c4ff10f333ccfc300ccc3300f1
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe00cffc20ff8ffef3083c23c0bf023308fc2
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccffccc00ff0cc3333cccc0f
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 21356967397
noncomputable def c807tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc333300ccc300cc03c30f000c3030ccc33f0
noncomputable def c807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1ff300f10f333cc3f30cf1
noncomputable def c807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c807tll c807tlr
noncomputable def c807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3fe3ffbffe0f08fc2fc08cc2f30bfc2
noncomputable def c807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f0cccf33fccff3f
noncomputable def c807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c807trl c807trr
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tll_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tll.values = true := by
  decide +kernel
theorem c807tlr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tlr.values = true := by
  decide +kernel
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c807tll c807tlr (by decide +kernel) c807tll_closed c807tlr_closed
theorem c807trl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trl.values = true := by
  decide +kernel
theorem c807trr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trr.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c807trl c807trr (by decide +kernel) c807trl_closed c807trr_closed
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 2163367397
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccfc300c03330f000c303003c03f0
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc40f1cf30fccff30cf1
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbfc20ff83c2f008cc2f308fc2
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cf3330cfc330ccff33
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 3443367397
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc70f1ff300f133c73ccc3303ccc030030c0c03f00330fcc
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cf33f0cc333fccfffe0ff8ffe3f08cc2f3083c2ff08c33
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 4723367397
noncomputable def c810tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc0330c0ccf0333c00c000c3c0303003000cc
noncomputable def c810tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffccf3f303fcccff330fcc30f33c3cc03f30cfcc
noncomputable def c810tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c810tlll c810tllr
noncomputable def c810tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c2fc00830c2cc30bf0f1003c700f13c3c4f002
noncomputable def c810tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc2ccf08f3c2fcf0bc3c200f0b03c230f0833c2
noncomputable def c810tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c810tlrl c810tlrr
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c810tll c810tlr
noncomputable def c810trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fefff0833feccffb3fc233f0bcfc20ff08ffc2
noncomputable def c810trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333c0cccc333f0ccff0330c0cf30333c0cc0333
noncomputable def c810trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c810trll c810trlr
noncomputable def c810trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33f3ccc3f33cfccf0f333cccff33303ccccf33
noncomputable def c810trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3f3f0f3fc3fcf0f03c3f0f0f33c3c3f0f
noncomputable def c810trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c810trrl c810trrr
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c810t⟩
theorem c810tlll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlll.values = true := by
  decide +kernel
theorem c810tllr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tllr.values = true := by
  decide +kernel
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c810tlll c810tllr (by decide +kernel) c810tlll_closed c810tllr_closed
theorem c810tlrl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlrl.values = true := by
  decide +kernel
theorem c810tlrr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlrr.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c810tlrl c810tlrr (by decide +kernel) c810tlrl_closed c810tlrr_closed
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trll.values = true := by
  decide +kernel
theorem c810trlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trlr.values = true := by
  decide +kernel
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c810trll c810trlr (by decide +kernel) c810trll_closed c810trlr_closed
theorem c810trrl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trrl.values = true := by
  decide +kernel
theorem c810trrr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trrr.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c810trrl c810trrr (by decide +kernel) c810trrl_closed c810trrr_closed
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 6003367397
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffccf3f303fcc03f30c3ccf0f30cfccf033000cc30330c00c000c3c030f003003cc
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff08ffc23cf0803c20cf0bf3c23c30bf0020c30bf0f1003c4f0f13c00bf0c2
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccf333fc0cc30333c0cc03330fff8f3fefcff833fe0c3fb30feccffb3ffe
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3fff0f03c3ccff3f3fcc3f0ff0fcc03f330fccff3303ccc3f33ffccc0ff3
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262082) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262082) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 8563367397
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ccc3000cc030c0cc3c03f000c3030ccc33f0
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13f33fccc3303cccf300f1
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8fc2ff083fe330bcc2f008f02fc083c2
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ccff3330cfc330ccc00f
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 11123367397
noncomputable def c813tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03303f0cfc300cccc00f000c30300cc30f0
noncomputable def c813tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf1cf30fcc3333ccc0f33fcc
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c813tll c813tlr
noncomputable def c813trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8fc2ff0803e330bcc2000bc02fc083c2
noncomputable def c813trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff330c3cf0ff0cc3333ffbffe30ccf33
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tll.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tlr.values = true := by
  decide +kernel
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813trl.values = true := by
  decide +kernel
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813trr.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 12403367397
noncomputable def c814tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3300ccc300ccc3c03f000c3030ccc33f0
noncomputable def c814tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008ff1ffc4c0233c7cf13f33fcc03c43f1
noncomputable def c814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c814tll c814tlr
noncomputable def c814trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fe3ffbffe0f08fc2fc08cc2f30bfc2
noncomputable def c814trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccc00ff0cc3333cccc0f
noncomputable def c814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c814trl c814trr
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tll_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tll.values = true := by
  decide +kernel
theorem c814tlr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tlr.values = true := by
  decide +kernel
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c814tll c814tlr (by decide +kernel) c814tll_closed c814tlr_closed
theorem c814trl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trl.values = true := by
  decide +kernel
theorem c814trr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trr.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c814trl c814trr (by decide +kernel) c814trl_closed c814trr_closed
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 16243367397
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc4cf1ff300f1f3c73ccc3303ccc030030c0c03f00330fcc
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcf33f0cc333fccfffe0ff8ffe3f08cc2f3083c2ff08c33
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 17523367397
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02f3c43f103c4fccff30cf10f300ccc3303f000c3030c0333cc
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3ccfc330ccff33fff83fe3ff8fc2f3083c2ff08c33
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 18803367397
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc330cccf33300c00c30300fc00cc
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc20fc7c023308cf13f33fcc03c7cf1
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cfcfe3f0bfc2f0f83fe
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fffcc33f3cffcf33ccff3333ccff3
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 21363367397
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1ff300f133c73cc3333ccc0f30fcc
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff83c23f0bfc2fc08cc23fc7ff1f00bcc2
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccc33f3cfc333fff8c33f0ccf33
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 23923367397
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c033000cc03030cc3c03f000c3030ccc33f0
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1300bcf10fc4ff1ff300f10f333cc3f30cf1
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c819tll c819tlr
noncomputable def c819trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8fc2ff080fe330bcc23c0bf0203083c2
noncomputable def c819trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcf33fccc33f30cfc333ffbffe00cc333
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trl.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trr.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 25203367397
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333cccc300ccc3303f0cfc333000c3030c3c300c
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f30bff1f00bf02f3c43f1ff300f133c4ff1
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33fff8c33f0cccfe0ff8c3e3f0bfc23cf8ffe
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f03cc3f30cfc0ff
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 886615397
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c40cf1003300ccc003c7cff0300300f30000c3c030f0fc0cf0c
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3300ccc33fe0fff830330c3083cc203f34f0023fc0803c2
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 886719397
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30c0cc03330cff830c200f083ffe03ff400f13c3c4c00c000c3c03000330f002
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 8572967397
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330cc030c0cf0330f0cfc033000c3030ccc000c
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13008cf1f3c4ff10f333ccfc300ccc3300f1
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff803333f83fe3ff83c23f08cc23c0bf02f30bfc2
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cc0ff03c3cffccc3f3f0cc3333ccc00f
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 9852967397
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc4f00203cc400f13c3c4c00c03c30c3f0000c3c03033fc000cc
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303f3c3033030cc03330cff80ffe0c3080cc200f083ffe
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 21372967397
noncomputable def c825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13f33fccf3303cccf300f1
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c825tll c825tlr
noncomputable def c825trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30cccfe0ff8ffe0f08fc2fc08cc2f30bfc2
noncomputable def c825trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcfff0fcc33f0cccf33fcccf3f
noncomputable def c825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c825trl c825trr
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tll.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tlr.values = true := by
  decide +kernel
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825trl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trl.values = true := by
  decide +kernel
theorem c825trr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trr.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c825trl c825trr (by decide +kernel) c825trl_closed c825trr_closed
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 2195367397
noncomputable def c826tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3300c0c3330cccc30f000c30300cc33f0
noncomputable def c826tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc73cc03330cc0f300f1
noncomputable def c826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c826tll c826tlr
noncomputable def c826trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc0330f38fceff38c33
noncomputable def c826trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c00ff3ccff3ffccc0f
noncomputable def c826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c826trl c826trr
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826tll_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tll.values = true := by
  decide +kernel
theorem c826tlr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tlr.values = true := by
  decide +kernel
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c826tll c826tlr (by decide +kernel) c826tll_closed c826tlr_closed
theorem c826trl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826trl.values = true := by
  decide +kernel
theorem c826trr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826trr.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c826trl c826trr (by decide +kernel) c826trl_closed c826trr_closed
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 2227367397
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccfc300c03330f000c303003c03f0
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f3c43f13fc40f1cf30fccff30cf1
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc330ff8ffefffbc33
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f3fcfff3f03cf0f
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 3456167397
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03fc330f08c330ccc0f133080cc00c300cc0c7cc2
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 4736167397
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0020f080f100c00ccc3330f1
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33ff08333cccff33
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 8576167397
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccccf3003c0f100c0c0c03303c2
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 9856191397
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23037c0dc0080f100c00ccc3330f1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf3333f0bfc20cccf33
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 9856215397
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f10034c0df0300cc00c000c3030031
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303fc330f0803330cc333
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 9856223397
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c33333ccc330f08033f0cfc0d0034c0d00c403000300cc03c40c2
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 9856239397
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20034c0df03403100c000c03300f1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c33300ccc33f0cccf3
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 9856255397
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d00c40f100f4c0cf033c3000c0c3000300cc
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0ccccf3003c03330cc0c233f7cfd0f0bc33
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 9856295397
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc3d00c00cc03c43c2
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 9856303397
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0fd30f4f3d03c403003303cc0fc43c2
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 9856319397
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303083c23cf7c3d0cf7f3d00f433103c430c00c000c0330c3d
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fc0f3c3c0cff3cc0f333ccf33f0cc333fcccc0f
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 11155367397
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03c40020f0bc0c00c000c30300cc
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303fc33f03803330cc333
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 11187367397
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc3c200c00cc03c4c3e
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 14976215397
noncomputable def c841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc3c0c0cc0f3000c0c30f0c3f30
noncomputable def c841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c40cd33343ccfc300ccf333fcc
noncomputable def c841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c841tll c841tlr
noncomputable def c841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc33ff343c200cfc33
noncomputable def c841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f3fcfff300ffc3f
noncomputable def c841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c841trl c841trr
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841tll_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tll.values = true := by
  decide +kernel
theorem c841tlr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tlr.values = true := by
  decide +kernel
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c841tll c841tlr (by decide +kernel) c841tll_closed c841tlr_closed
theorem c841trl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841trl.values = true := by
  decide +kernel
theorem c841trr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841trr.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c841trl c841trr (by decide +kernel) c841trl_closed c841trr_closed
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 14976223397
noncomputable def c842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0c0c33f0cf3c3ff000c3c30fcc000c
noncomputable def c842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0f33fcc00c4c0d
noncomputable def c842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c842tll c842tlr
noncomputable def c842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc33f0cc33303083c2f334fcdff34033
noncomputable def c842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffccc3f33cfcf33fcfc3f
noncomputable def c842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c842trl c842trr
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tll_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tll.values = true := by
  decide +kernel
theorem c842tlr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tlr.values = true := by
  decide +kernel
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c842tll c842tlr (by decide +kernel) c842tll_closed c842tlr_closed
theorem c842trl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trl.values = true := by
  decide +kernel
theorem c842trr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trr.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c842trl c842trr (by decide +kernel) c842trl_closed c842trr_closed
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 14976295397
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1ff300f10f300ccf330fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3f33cc3c20cccffdf3f43fdfff4ff3
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 14976303397
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f10f33fcc0fc7c0c0333cf000c3c30ffc3ccc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfccf33fcc3c23ff7ffd0cccc3f
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 16259367397
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0ffc33f338c330ccc0f10f080cc00c300cf0c4cce
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 16265767397
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f080020f0b3c2f0c40f100c00ccc3330f1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff3333cfcf30ccf333c038ccef338f33
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 16268967397
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff080ce0f0b3c23f0bc3103c70cc00c00cc30c70f1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fccf3f3cc03fccccf33333bcce0ccff33
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 16275367397
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1ff3c400f10ccc43f31fc3c400cc03330330c000c003300fc33f031
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfcf03f0c3cc3cf3030fcf3ce3ff38f0cefffc403c2033380333
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 16281767397
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc40002ff3c400f1fc3c7f3f1fccc7f031ff0c400cc000c00c3003333ff31
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f3c0fc30f30f3ccfc3f3ff38fcce3cf383f0e03038330e3c3380333
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 16291367397
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f833333cc0f10f080cc00c3c0cf0c4cfe
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 16297767397
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c7cf1f00bc3100c303003300f1
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33333ccffe33fbcfe0ffbffe
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 16300967397
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfe0ccccf303c43c200c00ccf0c4cfe
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 17555367397
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc30f0c3033c0c0c330f0cfc033000c3030ccc300c
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f023fc7ff130080f133c43cc03330cccf33cf1
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333f3bfce00cff0ef33bfc2f3083c2f0383ce
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff30ffc3ffcfcff3ffcccf33ccff33f3cc03f
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 17571367397
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc233c7cf1f008cccf33300c00c303003300f1
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccf3f0fc33f30cfc330ff8ffefff8333
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 17587367397
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30cccf3303ccc0300cc00c30300fc30cc
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc2f3083c2f3c43f1ff300f133c7c02
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf333ffbffef0fbcfe0ff8c33
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3ff3ccff3ffcc33f
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 21376167397
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c4ccc00c00f003303cc
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0ccccf33fcc33f
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 22656215397
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f080f10334ccd3c33f0c00c03300c300cc
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3f3ccff3330cfc330ccccf3
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 22656223397
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d333430d3037c0d3c3403103c430c00c000c033000d
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3ffccccf3f3cfc330ccc03303083c230ccf33
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 22656239397
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccf3f0fc33f33343c200c00cc03c4333
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 22656255397
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccf30f0833300fc0f103f7c0c00c0c0c0330cfd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 22656295397
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fccfd3ff43cc00c00cc03c43c2
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 22656303397
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3c20cccff30ff43f133f43cc00c00cc03c4ffd
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 22656319397
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3fcc33333cfc3f3ff43f133f43cc00c00cc03c43c2
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 23955367397
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338cce03c40c20f08f0cfc3000c00c03300c300cc
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3ff3cc03f30fcf33fccfc3300ccc330ccccf3
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 23987367397
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3c233f83cc00c00cc03c4ffe
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 76991437
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e000f3c233343c23f0b0fc03c4c3c00c3c3003f30f1
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 140991437
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70fc00c40f100f0c3c00c0c30f0c00fc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc2003b00ec3083c2c334ccd030b3c2
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 204991437
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038003cf080020f08fc2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 268991437
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e000f3c233343c23f0b0fc03c4c3c00c3c3003f30f1
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 460991437
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c3f0031c0c703c30f3c3000c0c3000f00fc
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3c23f0800ec308cc2c334ccd03083c2
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 524991437
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0b00e0f08002c00b3c2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 716991437
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c70fc03c4c3c00c0c30f0c00fc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec03b3c2c334ccd0f08fc2
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 908991437
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c40fc00c3c3030f30fc
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cffc20f0b3c23f0b00e
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 1100991437
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e00cf3c233343c23f0b0fc03c4c3c00c3c3003f30f1
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 1164991437
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370fc03c70f100f0c3c00c0c30f0c00fc
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f0800ec0383c233340c2c30b3c2
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 220991437
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c03cf0b0020f08fc2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 284991437
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f0033f083c2cf0b00ec3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 412991437
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc030038ccd0f0b00e03c4c3c03f3c3000c0c3000f00cd
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 476991437
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e300cccd00083c203f00f100c3c3030f000d
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 540991437
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc030f0800ec0380f13334c3c00c3c3003f0002
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 924991437
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfccd0f0b00e03f00f100c3c3030f0ccd
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1052991437
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333343c2c0380fc00c3c3030f00f1
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1116991437
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc330f0800ec0380f10334c3c00c3c3003f0ccd
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1180991437
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c40cd3cf0c3c0cf00fcf3c3f3033c3c3000c0c303cc003c
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300cc0cec338c330c3800ec0380c20f34fcd0f0b30e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
