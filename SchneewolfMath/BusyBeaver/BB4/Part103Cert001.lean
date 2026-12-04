import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part103
noncomputable def c203M : Machine 4 := unpackMachine4 10179128877
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f300f3c003d003f4c03203c0400c1000c030300c03003c1
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 11459128877
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff300f3c0cf303cc830f300fcc003d003f4300c000c0303000304c032
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 16579128877
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfcfdc0cbcf303f40c100f4c0c00c0c30f030cfd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 24259128877
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff0320fc8cf3030403d00c0c3030300fd
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1034328977
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d03f400230300c100c0c3003c03c1
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 207448977
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d03f403230300c100c0c3003c03c1
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 847448977
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d003f400c100f300fcc00f04330c0fc300cf0000c030300c03000cc
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0f33000380c0e000cc3cf20cfc80f320c0c803320c3c83ff2
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 796728977
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380f300c80fd33f400e00f7c0c0307c3000c0c303030c3d
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 861048977
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cc1f30403d30300c100c303030c30c1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc00ec3f4c02f00b00e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 239448977
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4c0c00c0c3033c0ccc
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300c03e0ff73fdc0cb03e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 879448977
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32030403d03f4ccc00c0c303033ccc
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1069368977
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc0fd0c080c203300c100c0c30303003d
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1339928977
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cc1f30403d30300c100c303030c30c1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00fb03e303ccf2c3f40f2c3cbcf2
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 828728977
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300c1f333f0c3330fccf030ff03030f3000c0c3033c0f0c
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fcc33e00f8c3e3cf8ffd03c8cfd0cf40fd0ff43f2
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 127128977
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03f7cc1c304cc100f700c3030c3000c303000300c1
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00c0c3c30c03ec0f8c3200cb032f0c8c03
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 574808977
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc1000f400c1cc3333ccc0c3073cf00c0333030000c03030cc3c3300c
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30f30c00c300cf8c33e0c30c0332000f8c0fd30cf400fd30ff4c03e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 8508888977
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3333ccc3c30c0cf033f0c33c0f30fcc3c3000c0c300cc3cf0
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cf803e30f8f3e0ff40fd33f433d00f4c3d3cf4ffd
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 21308888977
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330f0cffc0c0cf033f0c
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c220tll c220tlr
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e03ccc3e3ff403e0cf8cfd3cf40fd30f40c10f0403d0cf43fd
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 2236888977
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cc1f30403d30300c100c303030c30c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3c3f403ec0fb0f3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1027929077
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304cfcf3f00c133c3cf000c303030c0c3c
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0ccffdfff7c02c3f43fd00f703d03f73fd
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1031129077
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc0007001f3c0c3c00c0c3033c0cfc
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfffdf00bc0e0ff73fd00f40fdc3f4ffd
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1034329077
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c133f3cfcc304cf0f3c00f000c0c30c3c0c3c
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cfc02fff7002f0383fdcff40fdff0403dc3f4ffd
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1037529077
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f038ffd03f43fdfff40c133f3cfcf3c003030c0cf030f003d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1043929077
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3c33f3cf000c0c3033c0c3c
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f038ffd00f40fd0ff7ffd
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1047129077
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc100f7c3c33f3cfc33c3cf000c0c30f0c0c3c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfffdf00bc0ef3f43fdf0f40fd33f4ffd
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1050329077
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f4cfcf3f00c133c3cf000c0c3003c0c3c
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0ef038033000bc020ff4ffdfff400e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1059929077
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307c3c33f3cfc33c3cf000c0c30f0c0c3c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c02f0f83fd03f4cfdf3f4ffd
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1063129077
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010307cfc0007001f3c0c3c00c0c3033c0cfc
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfffdf00bc3e0ff73fd00f40fdc3f4ffd
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1066329077
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f0f8ffd03f43fdfff40c133f3cfcf3c003030c0cf030f003d
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1069529077
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f3cf000c0c3033c0c3c
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3ec0cfffd03f43fd3ff7c02
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1075929077
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f0f8ffd03f43fdfff40c133f3cfcf3c003030c0cf030f003d
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1079129077
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f0f0cfcf3f3cf000c0c3033c0c3c
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c02f0f83fd03f4cfdf3f4ffd
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 3776729077
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3f0fd00f40fd030403030c0c3cc307c02
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 8896729077
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f3f3300c0f0f03cfc0c03330000c030303c0c0f330
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c1000f400fd0fcf0ff3c3ccf3f33c03cf3ff3c
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0bf0023c30bf0c23f3f7fcfdfc3f40cfd0f3f4f002
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3fc0cf0cf3cf3cffc3cfc00ffcf0bc0333c3ccc0cf
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 16576729077
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f00b033f3cccfd00f40fdf0f003030c0c3c0307cfd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1038169077
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f3cf000c0c3033c0c3c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef03bffd03f43fd3ff7c02
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1310169077
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f7c0230380c100c0c3030f003d
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 2590169077
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0fdf008c0e00040c100c0c3030f003d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 3870169077
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c002f008c0e030403d00c0c3030f00fd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 7710169077
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f7c0230380c100c0c3030f003d
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 8990169077
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0fdf008c0e00040c100c0c3030f003d
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10270169077
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c002f008c0e030403d00c0c3030f00fd
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 14110169077
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f7c0230380c100c0c3030f003d
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 15390169077
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303803fc3f403d03f7c0203070013004c3c00c0c3000070c1
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 20510169077
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00fc03d03f7c0230f00c100c0c3003c03c1
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 21790169077
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f7c0230380c100c0c3030f003d
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 23070169077
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f40cfd00304003d030f4303c0f0f03c30000c030300ccc0333c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0c0383c0e0cc38f30200308fc023c0080c0200c08f0c2
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 2622169077
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f7c0230f80c100c0c3030f003d
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 9022169077
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fdf008c3e0c040c100c0c3030f003d
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 10302169077
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f40cfd00304003d030f4303c0f0f03c30000c030300ccc0333c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0c0f83c3e0ccf8f3023c308fc023c0080c0200c08fcc2
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 14142169077
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f7c0230f80c100c0c3030f003d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 15422169077
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d030403d30f4c3c00c0c30f0c3c3c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e33f7cfdf00bc3e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 16702169077
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f7c0230f80c100c0c3030f003d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 20542169077
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f4ffc03043c130f0cfc00c0c300fc03fc
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffffe03fccff33fbcfef008c3ef0f8ffe
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 21822169077
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fdf008c3e03043c100c0c3030f003d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 23102169077
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f40cfd00304003d030f4303c0f0f03c30000c030300fcc03f3c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0c0f83c3e0fcf8ff0200f08fc023c0080c0203c08f3c2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 5633529077
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c003300bc02c00c03d03f4c3c00c0c300304002
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 6273529077
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30800fd3c00800c1000c030300c0f0003d
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0cf30c03c0f3300f08c03300ccc00f3
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 10244729077
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c0200380c100c0c3030f003d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 10247929077
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fdf00800e00040c100c0c3030f003d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 10260729077
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c0200380c100c0c3030f003d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 10263929077
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fdf00800e00040c100c0c3030f003d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 10276729077
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c0200f80c100c0c3030f003d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 10279929077
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00fb03ec3f403d03f7c0203070013004c3c00c0c3000070c1
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 10292729077
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e303c03d03f7c0230f00c100c0c3003c03c1
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 10295929077
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c0200f80c100c0c3030f003d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 12033529077
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c002f008003030403d00c0c3030f00fd
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 12545529077
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03f7c0200cc0c10f040f000c0c3030f003d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 12673529077
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c03c0033003080cc200ccc003d003f4303c000c0303000304f002
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 23047929077
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f7c0203380c100c0c3030f003d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 23060729077
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c33f00c13cc0cf000c0c300cc0c3c
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfff0e0338c3ffc0bcc203f43fdf00bc0e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 23063929077
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fdf0080ce0c040c100c0c3030f003d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 23076729077
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f7c0203f80c100c0c3030f003d
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 23079929077
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d030403d30f4c3c00c0c30f0c3c3c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fe33f7cfdf008cfe
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 23083129077
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0230f80fe030403d00c0c3030f00fd
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 23086329077
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f7c0203f80c100c0c3030f003d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 23092729077
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304c3c00c0c300fc0cfc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcfefffbc3e03f43fdf0080fe
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 23095929077
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fdf0080fe03043c100c0c3030f003d
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 24449529077
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc020f0cc3f030403d00c0c3030f00fd
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 24769529077
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc00ff003f4f00200f0c00c100f04303c000c0303003c04003d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 24833529077
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd000080c3d00304003d003f4303c0f0f03c30000c030300fcc03f3c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0c0fc3c3f0fcfc00030300cff023f0080f023cf0803c3
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 25473529077
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc00ff03ccc0fc200ccc03f33c008003d003f4303c000c03030003040cc2
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 565529077
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fc3200f40fd30f8cfcf3f0c3c00c0c3003f00c1
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1039129077
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f3cf000c0c3033c0c3c
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0ec0cfffd03f43fd3ff7c32
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1176729077
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40c133f3cfc00f7cf030f3c3000c0c3033c3c3c
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cfc0efff7c32333bcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1205529077
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3200f40fd33f8ffcfff0c3c00c0c300ff00c1
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1208729077
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00c100f7c3c00c0c3030f0cfc
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0f8cfef3fbffdf3f43fd3ff7c32
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 8898329077
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c0c3030f033c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf203f7c3233cbc33
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 207449077
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07cfc03070c1c3c0c3c00c0c3003c0cfc
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300cbc32f0380fd3f07fc100f70fd
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 527449077
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003f0c80fd30c8c0e0304cfcf3f0c3c00c0c3003f003d
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1039449077
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc32f038ffd03f43fdfff40c133f3cfcf3c003030c0cf030f003d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 239449077
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f3cf000c0c3033c0c3c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0fbffd03f43fd3ff7032
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3855769077
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x65e73820001bcbce080001ce73828b2c0000e0ad4b00003820000f39ce08002000058d0008000e2b4048800048c0000000060004580001800000000c8049148000382
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x95a80002c7c04900fbb6701247de776892b0007a6e24580002c7c92b00fbcd22458001f7680021f799460122001d89804880fbcb20009bcef32a56a0007dda
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108500882) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379d80fbcef27de7797e5e779ce739c0038000), (unpackWindows 7 3 5 0x495a56a0092012248b00020000), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108500882) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1311769077
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3c03d03f7c3230f00c100c0c3003c03c1
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2591769077
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03f7c3233380c100c0c3030f003d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 3871769077
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3fc3203c83f2030403d00c0c3030f00fd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 7711769077
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f400fd00304333c0fcf0003d0c0f033300fcc00c30000c030300f0c03c3c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f0cf3830ce0f3383fce3cfc8f0f23f3c8f3323c0c8fc323fcc8fff2
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 8991769077
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d0f0403d0c04ffc00040c13cf0ff030f0f3000c0c3033c0cfc
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0fff3bcce3f38c0ffc3bff2f03bf320ff7c32f3c8cce
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 10271769077
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c80cfd3c0c80c3d00304003d003f4333c0c0f03c3c0ccc000300c0c03c300fcc03f3c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0ff38030f0f338fff20c33833ce3cfc8fcf200fc800f23ccc8ff323c3c80ff2
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 14111769077
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f40c133f3cfc00f7cf030f3c3000c0c3033c3c3c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cffc0e333bffd0ff4ffdf0cbcce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 15391769077
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33ff0c80fdc3f4cce00f70c13304c3c00c0c30030703d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 20511769077
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f403d0cf40c133f0ffc0f04f3c3fc0c3c03c003030c0f3033c00fc
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfffcef338fce00fff0ef038f0effcbc32fccbcf23038cce
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21791769077
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d03f40c133f0ffc00f4ff030f0f3000c0c3033c0f3c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfffcef338fce30ffc0efc3bcf2f0cbf32ffc8cce
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 23071769077
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338033f033c803f203fc8003d003f4303c000c0303000304f032
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 2623769077
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f7c3233f80c100c0c3030f003d
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 9023769077
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f4ffc0c040c13fc0c3c00c0c3033c0cfc
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe333c3cff0f8cfe03f43fdf0cbcfe
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 10303769077
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe00f3c03f203cc80cf203fc8003d003f4303c000c0303000304f032
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 14143769077
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00c100f7c3c00c0c3030f0cfc
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 15423769077
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfdf0cbcfe03f40c100f4c3c00c0c30f0f0cfd
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 16703769077
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03f7c3233f80c100c0c3030f003d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 20543769077
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4ffc03043c130f0cfc00c0c300fc03fc
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe33fc3ff33fbcfe0ff7c32f0f8ffe
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 21823769077
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f4cfc00c0c3030f0ffc
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfef0cbc3e33fbffe
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 23103769077
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc320fc8cfe030403d00c0c3030f00fd
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 6147129077
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070f000c0c3003c0c3c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c033c03f0fd3f0403d03f7c32
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 7695929077
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2552006376095483f8dd8000803ba75004583ffeb80117ffffae00027fee9d4012bffba6d00007fee890012a0fba6d004a800048c00000000600045800018000007fba24004580ffeb8
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x87ff6ab40027ffdaad012bfc6da94002000058d012a0c6da940020003aad0000000c80404a83ff4f4012bfffd3d0956fff84ec255a00613b095683f84ec012a03fd3d00007dd1201
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 641292275160) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2552001edf8954801fb7eab520ffff8aad48000fe2ab52007ff8aad4fffffe20127ffffee804983fffba25660fffee80498007fba0009ffb971495480003822566007fee8959fffffba
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaa6c0fff1fea9b7fffc7faa6c00031fc0027fff74f012bfffdd3ea9b001fc7f000803fdd3c95683ff727255bfffdc9c04a80077272553fffedfaa9b0000c1f255a007dc9c04a83ff74f
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 641162279806) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 570353093) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1fffc1ff80ff003fffe01fc0018ffdc7fb80038000), (unpackWindows 5 3 5 0x95255a4aa40020000), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 641292275160) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 641162279806) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 570353093) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 7727929077
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33c03cf0f03c00cf0333c0cfc03ff0000c0303003cc0303c
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c80f3d003f40ffd003040cc13fcf033fc0fff0003d
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fe3fff8fff2fffc8f0fe3cfcbf3f23c3cbf0f20cfc83ff2
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcf00f3c33cf0c33cf0cffc33cf3cf
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 10246329077
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e333c03d03f7c3230f00c100c0c3003c03c1
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 10249529077
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03f7c320c380c100c0c3030f003d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 10262329077
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d33f0ffc0304ff030f0f3000c0c3033c0f3c
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffc3bcceff3bff2f03bf320ff7c32f3c830e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 10265529077
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f430103043c13ff3ffcfcf0cfcf3f0001
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83fd3ff7ffd03f4cfd0cf4f3dfcf7cfd
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ffce333fccf3c3bf0effcbc0e0c3bcce
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 10278329077
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd33f3cfc0307cf030f3c3000c0c3033c3c3c
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c33e3cfbf3efff7c32f3f43fd3ff7c3e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 10281529077
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8ccff0c80fdc3f433e00f70c13304c3c00c0c30030703d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 10294329077
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100f4ffc3cf0cfc0304cf03fc0f3000c0c3003c0c3c
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcfe0cfbf3efffbcf2ffcbc3203f43fdfccbc3e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10297529077
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf0cf000c0c303cc0ff0
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f433d03f40c1f3f0ffcfff003d
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcf2ffcbc320ff4ffdfff7f32
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe3cfbf3ef3f8ccf
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 11651129077
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0c33c00fd3c0c80c0300c0400c1000c030300c0f0003d
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 11907129077
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f40cfd000f43f3c003040c3d0f0f03f300c0f03c30000c030300ccc0333c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c030f03c3c3ccf3ffc8fcf23cfc8ff323f0c8f3323c3c80c03
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 11971129077
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x876531049871d94c412634001f4c71ad0000b9d0008000e6b5d8d0007d310000ca408075a9800048c0000000c8075ab800018000000000600045800018001260001230002000058d
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x263476521add8d1d9486b000803b293c0498007627d6a6001d89f1ad00eca4fd4d20000e0b0ec329076924d20000e0b1ad00039dd013003b35470ec00ecd510130ca41da40001d94813
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2029134629953) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b2803b00038000), (unpackWindows 11 3 5 0x18d69d8d131ac3b002635a98093761c4c380020000), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2029134629953) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 12035129077
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c80cfd000c80c3d00304003d003f4333c0c0f03c3c0ccc000300c0c03c300fcc03f3c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c3ccf0cf3c0f0f0330c030f0c33c0c033cfc8fff23c3c803323ccc8ff323f3c800c3
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 12227129077
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f43f3c00304003d0fcc0303c000c030300ccc0333c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0f0f0c33c33cf3ffc80c333c0c8f0f23cfc8030f
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 12291129077
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fdc00f400fdf030700c130304003dfcc0733013cc04303c000c030300cc0400c1
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cf30c3c030fc0c3fc30f3f0cc3c33cf0cccc33030cf0c33f30cffc33
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 12547129077
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd000f40c3d00304333c0fcf003c10c0f03f30003c03c30000c030300ccc03c3c
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0f33c33cf03c3c0c3300c3c30cf3cfc8f0f23f3c8f3323c0c8fc323fcc8fff2
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 12611129077
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f40cfd000f43f3c003040c3d0f0f03f300c0f03c30000c030300ccc0333c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c030f03c3c3ccf3ffc8fcf23cfc8ff323f0c8f3323c3c80c33
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 12675129077
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c80cfd3c0c80c3d00304003d003f4333c0c0f03c3c0ccc000300c0c03c300fcc03f3c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c3ccf0cf3c0f0f03fcc030f0c33c0c3303fc8fff23f3c8ff32003c8f0f23cfc803f3
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 23046329077
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304c3c00c303030c00fc
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3cecf3bc32c0f40fdc3f4c0e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 23049529077
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f7c320f380c100c0c3030f003d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 23062329077
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d0cf4ffc3cf0cfc0304cf03fc033000c0c303cc0c3c
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3383ceff3bff2f03bf320ff7c32f3cbf0e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 23065529077
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43c100f4301f3f0ffcfff00c1
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fd0cf4f3dfcf4cfd
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33fc3cef0cbc0ef338fce
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 23078329077
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d33f3cfc0304c3c00c0c30f0c3c3c
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffc3e33f7cfdf0c83fe
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 23081529077
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbcfdf0c8ffe03f40c100f4c3c00c0c30f0f0cfd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 23084729077
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cfef3f8ffef0c803d03f4c3c00c0c300307c3e
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 23087929077
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f7c320ff80c100c0c3030f003d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 23094329077
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304c3c00c0c300fc0cfc
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fefffbc3e03f43fdf0cbcfe
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 23097529077
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdfff00c10f04cfcf3f0c3c00c0c30f0f0ffc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc32f0f8ffdf3f43fdfff7cfe
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 24835129077
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff00ffc0cc300cc80f3203f0c003d003f4303c000c0303000304f032
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 25475129077
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0fffc320fc83f3030403d00c0c3030f00fd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 772729177
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cc1f30403d30f00c100c0c3000f30c1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc0cec3f40c2c30b0ce
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1034329177
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803303f400200380c10f040f000c0c3030f003d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 3855449177
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003c03d03f403230f00c100c0c3003c03c1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 16655449177
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19961fbbee4a3d9beefb919960007ee40129beefaf28f60007ee4a3d87eefb900006fbb8900128001faf0049800048c00000000600045800018000007eee24004a1fbbebc
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21fb7a2e0009bede8b9ecc80003820009beed7149478000382cb320000e08002000058d0008000e6b40000003201011603f6fb0045f77dbec0001ddc48040021fbb5c5
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758369398500) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9479fbb6767b327eed9d9ecc80076760009ddf77489478007676cb32001d9db2ccf77ddb200080026938947f77ddb27b3203f76cb2cc80fddb27b33ddf76c800200fddd2
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3d9ddf73bd996777dcef0129ddf5f7e8f600fdcef665803f73bd9960000c9f01280001e9f2ccefbb676251fbeed9d9eccefbb676a3d8000327c04a00fd7df
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490902161014) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 637669465522) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3bbe80fddf767eec0038000), (unpackWindows 8 3 5 0xcb32f66404a128f665947b00020000), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758369398500) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490902161014) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 637669465522) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 218329177
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30c0800e033803d03f4c3c00c0c300304002
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 858329177
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230080fdc3f400203070c100c0c3030f003d
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0ce00cf033c038c0ecc08f0200380ce
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 795129177
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f400fdf030700c130304003dfcc0733013cc04303c000c030300cc0400c1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0cffc330f0cccc33f30cf3c33030cc00cec0338c30200c0b0302f0c0b0c33
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 219929177
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80fdc3f703203070c100c0c3030f003d
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3c0380ceccc8f32fccb0ce
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 859929177
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cfc0e0038c0e033bc3203f4032030403030c0c3c00f4332
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 796729177
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3f3c30f3c3c3cf0cfc
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c357tll c357tlr
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3ce3f380ce0cc830e3338ffd33f43fd3cf403d30f433d03f4032
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 1564889177
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c3030403d00c0c3030f00fd
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 542809177
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f400fdf030700c130304003dfcc0733013cc04303c000c030300cc0400c1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c0fc30300c0c00cec033b03033f0c83c32cf0c8cc32030cb0c32f30cbfc32
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 796889177
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4cc1f3040c100c0c3030f30c1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf0ce03f70fd0338333
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 861049177
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0fd33080ce30f00c100c0c30c0f003d
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part103
