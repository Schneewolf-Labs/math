import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c201M : Machine 4 := unpackMachine4 1047133277
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf3c0c0c33330f000c0c3003c0cf0
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ff1ffc43f1f0c40f1c3c73f1
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff7f3d0cf733d3cf40fd
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcce00ccc0ec00bc02c038cce
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 471933277
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c30303003d
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 409533277
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03c403d3cc0c0c00c0c300cc030c
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf0e330c3c30fcb3f2ccc80f2c3c8c0e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 217373297
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f38c0030ffc8c0f20cfc8300e003f400f1000f4300c000c0303003cc70032
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 537373297
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3b0033038cf23fc80ce03f40f100f4c0c00c0c300cc4c32
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1175453297
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03c403d3cc0c0c00c0c300cc030c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33c3b0330f08fc2303b333
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1175773297
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f100f40fd3030f0c00c0c303cc0031
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f3303830e3308fc20038f0e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1177373297
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03333c8ff230380f100f4c0c00c0c300cc40fd
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 3798493297
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec0cccf303c403d00c0c3030300fd
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 16598493297
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3303b033f3cccfd00f40fdf03003030c0c0c03c7cfd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1047133377
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c403d3330fcc00c4ff03030f3000c0c3033c0f0c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf3330038c0e0ff4c023c0830e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1048733377
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc00c40f13030f0c00c0c303cc0ccc
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf3303830e30c8f320038f0e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1176733377
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d0cf40313330fcc03c4ff03030f3000c0c3033c0f0c
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333338fcefcccc0e0c38f320ff4c320038f0e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 15383453397
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fdf008c0e30c40f100c0c30303003d
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 15385053397
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf100f40f130c7c3133c7c0c3333c3000c0c303033ccc
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffc323038cfdf0f40fdf3f7c0e
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 23064733397
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf40fd0cc40f100f4c0c3c30f3000c0c3033c0ccc
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc0ce3338c0e03c8cf23c3803f
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1047133457
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7c3c33f3cfc33c3cf000c0c30f0c0c3c
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfffdf008c0ef3f43fdf0f40fd33f4ffd
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 10263933457
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c00fdfc008300e3c0c400f1000c030300c0f0003d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 23063933457
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f3f0f00c0f030f0000c03030fc0c0f0f0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f4003d3c0f7f0313c3f3f0fc3c0c400f1
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff7f0fd00ff400fd0ccf4f33dfccf4f0fd
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fff0ce3c0fc30cefcff7f0020c038f0ce
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1176733457
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3df0f7c3133f3cfc03c7cf030f3c3000c0c3033c3c3c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0ccc0efff7c32333bcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 10265533457
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cfccc0303cfc0f03330000c03030fc0c0f330
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03dfc3c4003d3c0f400f1fccf0f031fc0c4f0f1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfdfc3f40cfd0f3f400fd0f0f4fc3dff0f4f0fd
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ff30e3c33c330efc0c8300efc038f30e
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 23065533457
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf4003d03cf7f031fcff0f031003c433fc0c0f3f03c3cfc000300c0c033f0fcfc0f3fc
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffcf38f0ff0cf3bf0320c038f3ce3fff40ffd0fff4f0fdffcf400fdfc3f7fffd
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1047133477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f7c3c33f3cfc33c3cf000c0c30f0c0c3c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cfffdf008c0ef3f43fdf0f40fd33f4ffd
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1176733477
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d00f7cfc03c4c3df0f3cf030f3c3000c0c3033c0cfc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cfc0ef0c8c0e33383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 534493497
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fd30380f100c0c3030f003d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 9558493497
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4c0ef00c0f100c0c3030f003d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 11286493497
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0fd303bc3333f00f100c0c3030f003d
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 24086493497
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2454493497
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3df3c403d03c4cfcf3f0cf130f0cf0f3c0c3000c3030f0c3c3c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff33bc33f03bffd3038cce0ff4cfdf3f7f3d0cf4f3d03f4ffd
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 8854493497
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 10134493497
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f133f3cfc00f7cf030f3c3000c0c3033c3c3c
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03cccefff4c0ef33bcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 11414493497
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15254493497
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d33f3cfc03c7cf030f3c3000c0c3033c3c3c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f3038ccef3383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 19094493497
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7cfc03c403df3c0c3c00c0c3033c0cfc
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef33bc333ff7ffdfcf40fd0ff4c0e
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 21654493497
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 22934493497
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3df3f00f100f4c3cf0f0cf000c0c30f3c0cfc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fcc0e333bcce0ff4ffd03f4cfdf3f7ffd
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 24214493497
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 10198493497
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f133f3cfc00f7cf030f3c3000c0c3033c3c3c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc33fff4c0ef03fcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1303133577
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c3030f3331
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30380cec338cc2c0f40fdc3f7cc2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 7703133577
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec03c0fd3308c0e0cc40f100c0c3030f003d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 14103133577
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c3030f3331
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30380cec338cc2c0f40fdc3f7cc2
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 20503133577
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4ffc0cc40f13fc0c3c00c0c3033c0cfc
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0f3b03fc3fcc0e0ff4cc23f080ce
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 21783133577
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33c4ff100f4331f3f0ffcfff00f1
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3308fc230383fd3cf40fd33f4ffd
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfce333bcce0f3bfce
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 23063133577
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec0fc0fd3308c0e0cc40f100c0c3030f003d
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1304733577
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fcffc303c30f0cf0f3c0c3000c3030f0c0ff0
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cf1f3c403dfff0331f3f33fc3ff00f1
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fc8ffdfff4cf233f7cfd3cf7f3d03f43fd
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cfceff3bc0f333bcce303bc0e03383ce
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 7704733577
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0fd33c8c0e0cc40f100c0c3030f003d
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 8984733577
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf433103c4ffc33f3cfcfff0c3c3fc3ff033c003030c3c30f3c3c3c
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c3ce0338cce3f38ff23ff4cf233f433d3cf40fd0ff4c0e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 10264733577
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0fd33c8c0e0cc40f100c0c3030f003d
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14104733577
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403d0cf4331f3f0ffcfff00f1
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efff4cf23fc83fd03f4cfdf3f4ffd
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcfce333bcce0f3bfce
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 20504733577
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf433103c4cfc00c0c3030f0ffc
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc0ce33c8ff230383ce
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 21784733577
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf433d0cc4ffcfff00f133f0c3cf0f0cf000c0c303fc3cfc
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcfce33383cef0fcff23038ffd33f43fd33c80ce
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 23064733577
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf4ffc0cc40f13fc0c3c00c0c3033c0cfc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3ce3f3bc3f30380ce0ff4cf23fc8cce
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 8984733597
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf433103c4ffc33f3cfcfff0c3c3fc3ff033c003030c3c30f3c3c3c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03c0cff33cff23ff4cf233f433d3cf40fd0ff4c0e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 11670493597
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f4c0e0c0c0f100c0c3030f003d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 18454493597
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef00cc3f03c403d00c0c3030f00fd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 19094493597
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f43fd3cf403d0cf7f3df3f0c3c33f0cf000c0c30f3c00f1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330fcccefff4c0ef33bc3f
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 23064733597
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd0ff403d0cc40f10cf4c3c33f0cf000c0c303fc0ffc
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3ce3f38c0e0fc8ff2333bc3f
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1047141217
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc023038ffdf3f43fdfff7c3d03c403d30c403033c3cf0f0c4cfd
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1303461397
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0230380f100c0c0c30c403d
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 3863461397
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000bc0230380f100c0c0c30c403d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 7703461397
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0230380f100c0c0c30c403d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 10263461397
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000bc0230380f100c0c0c30c403d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 14103461397
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30c7c3103c4c0c00c0c30f0c3c0c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f303803f30ffcfdf0f40fd33f7c02
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 15383461397
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230380f100c0c0c30c403d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 21783461397
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230380f100c0c0c30c403d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 23063461397
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3038f0e030bc02fc0bcc203c4c313cc4c0c00c03303c3003d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2583461597
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0230380f100c0c3c30c403d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 7703461597
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cff30bc02fc08c0e03c4c313cc4c3c00c03303cf003d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 10263461597
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cff308302fc08c0e00f4f3103c4f3c00c0c3c30c7c02
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 14103461597
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230380f100c0c3c30c403d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 15383461597
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff303bc3df0080ff00f7c3103c7c3c00c0c3c30c4c3d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 16663461597
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230380f100c0c3c30c403d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 20503461597
noncomputable def c273tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x6efaedadb17bd9b6b6c6ef66dadb17bebb6b6c00b00654f002d9b6b5c0000000c00001544300000ad10c0002ebb6b5c
noncomputable def c273tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1120b15000003140400110c5010000082c557bc0999746ef00c65d17bc0499746ef01265d1bbc099974
noncomputable def c273tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101938567540) c273tlll c273tllr
noncomputable def c273tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb5c6565816ef66d8de57bebb63796efaed8de402eb8173d00b5513c8402eb44f2100b5605cf57bd9b6379
noncomputable def c273tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb5ed7af956ef6606e357beb81b8d6efae06e36f6edae581bdb4999606f6e6665812d7b6b96057bd981b8d
noncomputable def c273tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 203688404353) c273tlrl c273tlrr
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 738201377) c273tll c273tlr
noncomputable def c273trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x50002039bbc049da16ef0267684b3c000602bdb9a8be557bc019da12d71a8be56f6cca2f95bdb4a8be55bbc031da1
noncomputable def c273trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b9404a866bdd000992979401a8566e500ca198b3c656046005ad1203af74000c1abdd00048c8b3edae046
noncomputable def c273trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 357845006) c273trll c273trlr
noncomputable def c273trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f8edae0b6be331982daf8d2660b6be399982d9796bb5eaebdd0009a697959b5eae6e566d7ab9b96bb5eae
noncomputable def c273trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f6edaedbf2d7999b6fef6e666dbf2d7b6bb6fcb5d266dbf000b6b44bcb5cc66dbfbdb319b6fef6d266dbf
noncomputable def c273trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 6639919) c273trrl c273trrr
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 118447777894) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 203723091861) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0xaed66db6b026999499319195012ad155100c006000), (unpackWindows 6 2 6 0x6ef5efbdb2d700b000), c273t⟩
theorem c273tlll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlll.values = true := by
  decide +kernel
theorem c273tllr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tllr.values = true := by
  decide +kernel
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101938567540) c273tlll c273tllr (by decide +kernel) c273tlll_closed c273tllr_closed
theorem c273tlrl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlrl.values = true := by
  decide +kernel
theorem c273tlrr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlrr.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 203688404353) c273tlrl c273tlrr (by decide +kernel) c273tlrl_closed c273tlrr_closed
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 738201377) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trll.values = true := by
  decide +kernel
theorem c273trlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trlr.values = true := by
  decide +kernel
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 357845006) c273trll c273trlr (by decide +kernel) c273trll_closed c273trlr_closed
theorem c273trrl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trrl.values = true := by
  decide +kernel
theorem c273trrr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trrr.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 6639919) c273trrl c273trrr (by decide +kernel) c273trrl_closed c273trrr_closed
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 118447777894) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 203723091861) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 21783461597
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d0fc403d30f7c3103c7c3c00c0c3c30c4cf1
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0e33380fffff7c02f3f43fd3ff4c0e
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 23063461597
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0e3c383c2fc0bcc2ff0803d3cc40f13cf00300cc0c3c30c7c02
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 10647941217
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0ef00800e000c03d0008c3100c003103c4c02
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 11287941217
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cf10fc403d30c7c3100c00f000c40f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccce00cc00f0038c0e0008c02f00bc0e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 11927941217
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3038003003c03d00c0c3103c7c02
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 12567941217
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33c43f100f7c3100c00f030c40f1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc0e0cf7c023038cce
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 23447941217
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200f7c02fc08f3100c0c310cc40f1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0cef308c0e3c38303
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 24087941217
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc7c3100c00f030c4331
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3df3c43f100f7c3d
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c3bcc2fc080c23308c0e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f333bcce0ccfc3f
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 24727941217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0eff08c0e0f0ff0200f7c023cc40300cc0c3103c7cc2
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 25367941217
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf433d3cf4c3dffc403df0f43f133c7cf1f0c40300fc0c3103c4ff1
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccfceff38cce303bc0ef338c3f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 408741537
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7c31fff0c3103c43fc33f3cfcf0f00300fc0c3c03f0ffc
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f3bfce3338c0ef03bccefcf433d3cf4c3dffc403df0f7c32
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 408741577
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d3c0f7f0f10c3c4f0f1000f4f031fc0c7f03c000c0f03c0c0c400f1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cefc00c30ce3c03bf00e3c338f032fc0c8f33d00cf4333dfccf4300e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1048741337
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d3c0c83c313ff303031003c4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff3ffccff0f3ff3cff033ff0cc300e3ccc8ff320f03bf333
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1048741357
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c4cf1f3c4c3100c0cccf333c31
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef03bf3df0f433d3cf7c32
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1048741537
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf1fff03fc3ff0cfc00c03f0f3f0c31
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fcef0c8f3dfcf7c3d00f4c3d0cf4c0e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1048741557
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc323038ffdf3f43fdfff7c3d03c403d30c403033f3cfcf0c4cfd
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1048741577
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333d3c0f7f03dfcfc433f13cfc4003d3c3c7f031003c7f0fc000c0f0fc0c0c7f0f1
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333cf3bf3cefc33bf00e3c33833cefc0cbff3d3c0c83f3dfccf40f3d3fcf4300e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1176741217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c403d30f40f100c0c31f0c4cf1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338c0e3cf7f3df0cbc0e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1305061397
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc30c70f000c00f03333c31
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fccef038cce0c3ff3df0c833d30f7c3d3cf4c0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 2585061397
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3230380f100c0ccc30c403d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 3865061397
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f330c31f0c7ff000c03f03fc0ccc
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf7ff1f3c43f13fc403d
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c80f2c3c8ffd33f7cfd0ff7ffd
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fff3830f3c3fcce303bc0e3338fce
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 7705061397
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3830fffcbf32f3c8c0e00f4f3103c4fcc00c0ccc30c7c32
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 14105061397
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c403d3333ccc00c0cf0f3c0c31
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f303833f3cffffdf3f43fd3ff7c32
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 15385061397
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c3100c0cccf333c31
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc0e30f7c3df0cbc0e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21785061397
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3833fffcbf32f3c8c0e00f4f3103c4fcc00c0ccc30c7c32
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 2585061597
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c0cfcf3f3c31
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0e03f70fdf0c83cf
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 7705061597
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3038f0ef3cbc32fccbff203c4c313cc4cfc00c03303ff003d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 14105061597
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3230380f100c0cfc30c403d
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 15385061597
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0c8cfdf3f4c0e00f7c3103c7cfc00c0cfc30c7c3d
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 16665061597
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cf1f3c403d30c7c3100c0cfcf3f00f1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcce0ffcfff303bc0e3cf7f3df0c8cce
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21785061597
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf7c3d0cf403d3fc7ff130f7cf103c4cf130c403033f3cfcf0c43f1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3f38ccef33bfce303bffdf0c83fd33f7cfd3ff7c0e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 23065061597
noncomputable def c305tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x87958bdef000076e40000000003281000006d4e328103def000076e40000000000180000003b6a71800000f000076e47bdef000076e4
noncomputable def c305tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf3b6b28bd8c5ef00007ca9000003b6b28bd045ef00007ca90000f00000ca10000f3b6a7ca17bdef00007ca97c5ef00007ca9
noncomputable def c305tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1833863061) c305tllll c305tlllr
noncomputable def c305tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7be2f3b6b28bd8c5ef3b6b28bd0022f3b6b28bd03e2f3b6b28bd045ef3b6b28bd03def3b6b28bd7bdef3b6b28bd8bdef3b6b28bd7c5ef3b6b28bd
noncomputable def c305tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8bdf13b6b28bd03df13b6b28bd7bdf13b6b28bd000113b6b28bd0462f3b6b28bd7c62f3b6b28bd8c62f3b6b28bd001f13b6b28bd
noncomputable def c305tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2460909883304125) c305tllrl c305tllrr
noncomputable def c305tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2127005690045) c305tlll c305tllr
noncomputable def c305tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8c6313b6b28bd8be313b6b28bd046313b6b28bd7c6313b6b28bd03e313b6b28bd7c5f13b6b28bd8c5f13b6b28bd002313b6b28bd7be313b6b28bd
noncomputable def c305tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x23101db5cc97c5f101db5cc98c5f101db5cc98bdf101db5cc9001f101db5cc903df101db5cc97bdf101db5cc9045f101db5cc9
noncomputable def c305tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73045597385) c305tlrll c305tlrlr
noncomputable def c305tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1ef01db5cd97bdef00000cd98bdef00000cd97c63101db5cc97be3101db5cc98be3101db5cc90463101db5cc98c63101db5cc9
noncomputable def c305tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7c62f000ea7e58be2f000ea7e50462f000ea7e503e2f000ea7e57bdef000ea7e58bdef000ea7e50022f000ea7e57be2f000ea7e5
noncomputable def c305tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68096707438565) c305tlrrl c305tlrrr
noncomputable def c305tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68380205472969) c305tlrl c305tlrr
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 76902386313405) c305tll c305tlr
noncomputable def c305trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1101dba7e58c5ef000167e50000f3b6b67e5001ef01dba7e5045ef000167e503def000167e57bdef000167e58bdef000167e57c5ef000167e5
noncomputable def c305trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3e3101dba7e58c5f101dba7e50023101dba7e5045f101dba7e503df101dba7e57bdf101dba7e58bdf101dba7e57c5f101dba7e5
noncomputable def c305trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2134629918693) c305trlll c305trllr
noncomputable def c305trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8be2f000edce90022f000edce903e2f000edce97be2f000edce98c63101dba7e58be3101dba7e50463101dba7e57c63101dba7e503def000edce9
noncomputable def c305trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7bdf900000b1e000050000040e000053b6a740e7bdf9000003827c62f000edce98c62f000edce9001f9000003820000001db5382
noncomputable def c305trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77167678381289) c305trlrl c305trlrr
noncomputable def c305trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2179442530822117) c305trll c305trlr
noncomputable def c305trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7bdef01db593e0000f01db593e001ef01db593e03def01db593e7c5f900007536001f901db5b1e7bdf900007536045f9000075368c5f900007536
noncomputable def c305trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x462f01db593e7be2f01db593e8be2f01db593e0022f01db593e045ef01db593e7c5ef01db593e8c5ef01db593e03e2f01db593e
noncomputable def c305trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2460634039671102) c305trrll c305trrlr
noncomputable def c305trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7c639000edd568be39000edd5604639000edd5603e39000edd568c62f01db593e03df9000edd5600239000edd567be39000edd56
noncomputable def c305trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c5ef000edabf045ef000edabf7c5ef000edabf7bdef000edabf00000000edabf001ef000edabf03def000edabf8bdef000edabf
noncomputable def c305trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469747930094934) c305trrrl c305trrrr
noncomputable def c305trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2188230033889598) c305trrl c305trrr
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2460676958194462) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469704980408293) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1db5000ed3b6a70000700000), (unpackWindows 31 4 5 0x8c6317c631046318be317be3103e31002318c5f17c5f1045f18bdf17bdf103df1001f1000118c62f7c62f0462f8be2f7be2f03e2f0022f8c5ef7c5ef045ef8bdef7bdef03def001ef0000f00000), c305t⟩
theorem c305tllll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllll.values = true := by
  decide +kernel
theorem c305tlllr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlllr.values = true := by
  decide +kernel
theorem c305tlll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1833863061) c305tllll c305tlllr (by decide +kernel) c305tllll_closed c305tlllr_closed
theorem c305tllrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllrl.values = true := by
  decide +kernel
theorem c305tllrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllrr.values = true := by
  decide +kernel
theorem c305tllr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2460909883304125) c305tllrl c305tllrr (by decide +kernel) c305tllrl_closed c305tllrr_closed
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2127005690045) c305tlll c305tllr (by decide +kernel) c305tlll_closed c305tllr_closed
theorem c305tlrll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrll.values = true := by
  decide +kernel
theorem c305tlrlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrlr.values = true := by
  decide +kernel
theorem c305tlrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73045597385) c305tlrll c305tlrlr (by decide +kernel) c305tlrll_closed c305tlrlr_closed
theorem c305tlrrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrrl.values = true := by
  decide +kernel
theorem c305tlrrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrrr.values = true := by
  decide +kernel
theorem c305tlrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68096707438565) c305tlrrl c305tlrrr (by decide +kernel) c305tlrrl_closed c305tlrrr_closed
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68380205472969) c305tlrl c305tlrr (by decide +kernel) c305tlrl_closed c305tlrr_closed
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 76902386313405) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trlll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlll.values = true := by
  decide +kernel
theorem c305trllr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trllr.values = true := by
  decide +kernel
theorem c305trll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2134629918693) c305trlll c305trllr (by decide +kernel) c305trlll_closed c305trllr_closed
theorem c305trlrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlrl.values = true := by
  decide +kernel
theorem c305trlrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlrr.values = true := by
  decide +kernel
theorem c305trlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77167678381289) c305trlrl c305trlrr (by decide +kernel) c305trlrl_closed c305trlrr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2179442530822117) c305trll c305trlr (by decide +kernel) c305trll_closed c305trlr_closed
theorem c305trrll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrll.values = true := by
  decide +kernel
theorem c305trrlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrlr.values = true := by
  decide +kernel
theorem c305trrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2460634039671102) c305trrll c305trrlr (by decide +kernel) c305trrll_closed c305trrlr_closed
theorem c305trrrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrrl.values = true := by
  decide +kernel
theorem c305trrrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrrr.values = true := by
  decide +kernel
theorem c305trrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469747930094934) c305trrrl c305trrrr (by decide +kernel) c305trrrl_closed c305trrrr_closed
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2188230033889598) c305trrl c305trrr (by decide +kernel) c305trrl_closed c305trrr_closed
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2460676958194462) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 3) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469704980408293) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 10649541217
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc803d30cbc3230c4f3100c033000c40f1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3033cccf303830efccbcf2ffc8f0e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11289541217
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7f3103c4cf130c7c3100c03f000c4f31
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cf4f3dfcf4c3d3fc7ff100f7c3d
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3bc0e0c38f0ef3cbff20cc8f32fcc8c0e
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0f3f338fceff380cf
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 11929541217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3c3bff23038003fcc803df0c8f3100c0c3103c7cf2
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 12569541217
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1f0c4f3100c00f030c7f31
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323cf7f3df0cbc3dffc403d30f433d
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcce3f3bfce3c3bf0effc8c0ef038cce
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 23449541217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803df0cbf320cc4f3100c033030c40f1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3ff3038f0e0fc8ff2ffc83ce
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172
