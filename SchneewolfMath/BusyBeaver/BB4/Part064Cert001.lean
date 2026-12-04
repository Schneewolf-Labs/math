import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part064
noncomputable def c202M : Machine 4 := unpackMachine4 422157267
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000c4c00d000c8300c0000330000003030cc
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c00fe00ff80ff2003c830f200fc8c03e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 486157267
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300300ff80003300f830320c3c800fe30034003100034300c0000330000c330c032
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 550157267
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203c8032003700dc0c8fcc00c4c0c0000c003333031
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300f3fec3f83fe000c03ec0fb3f233c83f23fc80fe
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 806157267
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32c0c8c320034c31f0c700d00c4cccf330c0c0000c00f033031
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3300ccffefffb0330ff8cfef3f80fef3cb03ec3fb3fe
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 870157267
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf2c0c800dc034c3200c4cccf330c0c0000c00f033031
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc0333ffbffec0cfcfe0ffb0fec0f80fe33fb3fe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 934157267
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf2003700dc0cbccc00c4c0c0000c003333031
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfffe00cf0330ffb3fec0f80fec3f8ffe
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1062157267
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3430cc000c4033100300300c000003000cc00000cc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033003f803fe000cc003e300c830320c3c8c03e
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1190157267
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c80f2003700dc0c8fcc00c4c0c0000c003333031
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc330ffb3fe00cf03e03fb3f233c83f23fcb0fe
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 166197267
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f4ccc0000c003030031
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fe30c8cf2c0fb0fe
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 294197267
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f4ccc0000c003030031
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fe33cb03e03f83fe
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 806197267
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230c803dc0c7c31c0f4cccf330c0c0000c00f030031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c330ffb3fe3ffb0fe33fb03e33cbcf203fbcfe
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 934197267
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cb03100f703d3333ccc0000c003030031
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c33c3f83fef3cb03e03fb3fe
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 102237267
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32c0f703100f40323f30c0c333000c0000c00c030031
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f3fec3f83fe030cff2c0f83f2c3c8cf2cfc80fe
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 166237267
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f4ccc0000c003030031
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cff80c3c30f0fe33cb03e03f83fe
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 230237267
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c803dc0f703233300310000c003033031
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cff80c3c30f0fe00fb03e03f83fe
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 422237267
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c80031300f4030c0000330000c03030cc
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c00fe00ff80ff2003c830f200fc8c03e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 486237267
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d00cf43ccc000c40331cf300300c000033000cc30030cc
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30c00fe00ff830c30f3c8c03e300c830320c3c8c33e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 550237267
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cc00000c003c00fc0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb03230c833dc0c403dc0f733d
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3f23fc8cf23cc80f2c3c83f2
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c3feccf80fec3fb3fe
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 742237267
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c0c403dc0f4cccf330c0c0000c00f030031
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fff80f3c3cc3fecff80fef3cb03ec3f8ffe
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1062237267
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff830f3300f830320c3c800fe300f403cc000c4300c0000330000c330c032
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1190237267
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cb03100f703d3330fcc0000c003030031
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cc3fecff80f3c0f80fe0fcb3f23fcb0fe
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1510085287
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f230cb03100c80f23f30ccc0f30c0c000000c0330031
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33f3fe000f0fe3fc80fe0ffb003
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 5350085287
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f230c80f2c3c8031c0c4ccc0000c0c3f30032
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33c003c00c3fe03fb0fecff800f
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 9190085287
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fccff30ccc0000c0cf033ccc
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c32f0cbf3130c7c313cc4032
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8ff2f3c83f2cfcbff2
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33fffe0ffb3fe3ffb003
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 11750085287
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2c0c8c3203c8031c0c4ccc0000c0c3f30032
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf300cf03c03c3fecff80fecfc8ff2c3fb003
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 14310085287
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fccffe3000c00fe0cfcb33f203ff83032000c700320cf3000000c033300cccf30c0f2
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 18150085287
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ff30031c0c7ccc0000c0c3330fcc
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf230c80f2c3cbcf2
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03fffb003300f3fe03fb0fe0ff8ffe
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21990085287
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cbc0f2c00c8f3f1fcfc43032000c4f3ccfcf33f00c00000300c0cf3033f1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fcc0033fffbfffef000ff0fe03ff800fe3cfcbf3f23c3f83ffe
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 23270085287
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c803230c80f23f300310000c0c3333031
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff003c0ff0ffc3f83fecfc8ff203fb3fe
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 24550085287
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2000c700320c0c833cc00000300ccc03333cc
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff3000c33c3ccf0c0ffeccfc800fe303f8cffe
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 422109287
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00cc3203c83f200c400d0000c003030032
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 422149287
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00cc3203c83f200c400d0000c003030032
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 422157287
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c80fe000c0310000c00303000d
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 422221287
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc40031003c4300c0000030003c000f00c
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c30fe3000c303e0c0f400fd0c0c800fe
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 422229287
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0f20fc80fe00c403d0000c003030c32
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 422237287
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c303f8c323ccb00300c4c0c3c303000000c003c0003d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 550085287
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3fb00300c40003030c32
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 4454085287
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c3f203fb00300c8c320000c0c00c40f2
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 8294085287
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc320000c0c00c40fe
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 9574085287
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc320000c0c00c40fe
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 10854085287
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c3f203fb00300c8c320000c0c00c40f2
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 742149287
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc3032003f800310000330000c030c00d
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 742237287
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cf03303fb0fe03cf03dc0c403df0300003000c0c00c4c32
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1062101287
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe30c830dcc34c3e03c4031c0c4cc00003c003030c0d
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1062109287
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc0f20fc80fe00c430d0000cc03030c32
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1062133287
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccf3203fb3330c34f0c00c4fc00000cc03030c32
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1062141287
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccf3203fb3330c34f0c00c4fc00000cc03030c32
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1062149287
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80310c34c0c0000cc03f00f0c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc0fe3cc80f20fcb033
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1062173287
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3203f80310000cc0303033d
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1062181287
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f4031f0c4cf1f300c0c0003c003303c0c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc0fe33fbcfe30cbc320cf4f3dfcf7c3e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1062221287
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc4033d000c4f30c3fc300cf10c030f3c03ff00f0c00000030c03f300f00c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03ccc033f00cfccf30c3f83f3e003f830320fcf40cfd0ccf83cfe
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1062229287
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc0fe03c83f2c0ccc3200c433d30300003300fc03c30f32
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1126149287
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c7cf10034c0c0000c00f000031
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330fbc3e03f83f200c8c3203c803e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1126229287
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfef0fbc3d30c80fef3c403133c4c0c0003c00f030c3d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 3750085287
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03c3fe03fb0fecffb03130c8ccc0000c0c00c4cf2
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 16550085287
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cb03130c4c323333ccc0000c0cf030031
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcffefffb033f3f83fe03fb0fe33fb3fe
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 17830085287
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fc3fe03fb0fecffb03130c8ccc0000c0c00c4cf2
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 5094085287
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc320000c0c00c40fe
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 8934085287
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33cc803130c8c0c00003003c300fe
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 11494085287
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83323cc80310000c0c3c30c32
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f303fb033cccccf3
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 17894085287
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff33f8c3203fbc0c0000c0c00c7cfe
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 21798157387
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3230f80fe00c40f10003c003030c0d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 25446085387
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbfcc00c43f13c33f0c0000c0cf033ccc
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00fcc3f3cfc0f303f8cfe3ff83f3
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1318157427
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3203f80310003c0030f0c0d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2598157427
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3203f80310003c0030f0c0d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 3878157427
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe003cc3203c83f200c4c0d0003c0030f0032
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 7718157427
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3203f80310003c0030f0c0d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8998157427
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3203f80310003c0030f0c0d
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 10278157427
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe003cc3203c83f200c4c0d0003c0030f0032
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 15398157427
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c7c3c0003c0030f0031
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30cbc3203fbcfe
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 16678157427
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3203f80310003c0030f0c0d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 20518157427
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfcf3f0c3c0003c000303c3c
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff803f30fccf23037c0d30c80fe
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 21798157427
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3230f80fe00c40f10003c0030f0c0d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 23078157427
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f20fc80fe00c4c0d0003c0030f0c32
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 7718237427
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f80cf30c8c3d3cf4f323cf3cc030f03000003c00fc00031
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 10278237427
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c3cf3cc00003c00fc03fc0
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f203f8f323cf4c320cc80f2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 14118237427
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 15398237427
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 16678237427
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e03f80310003c0030f0c3d
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 20518237427
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc30f3c3c0003c000f00cfc
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3fe03fccff33c8ff230f7c3d30c80fe
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 23078237427
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f203f80310003c0030f0c3d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1510085487
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c803130c7c31f0f0cfc000300030f3cfc
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefffbc0333fbcfe33cbcf203f83fe
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 2790085487
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0c703230cbcfc0000c3c33f0031
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffef00f3fe03fb0fe0ff8ffe
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 4070085487
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc030ffbcf203f8ffe30c8031c0c8cfc0000c3cf3f0cf2
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 5350085487
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32fff0031c0c7cfc0000c3c33f0ffc
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf230c80f2c3cbcf2
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03fff8003c00f3fe03fb0fe0ff8ffe
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cfcf3f0cfc03fc0f033fccf
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 7910085487
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffef00c3fef3c80fe3ff8c3200c703233f000030f3c3cf3f0cf2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 11750085487
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2f00c83032003c8003100000303c3c3f00032
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0003c300f3c03c000303fc800fe0cff8f003
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 15590085487
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc31c0c8c3233f3cfc0000c3cf0f0031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00fcfef3c80fe33f83fe
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 16870085487
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c703230c8cfc0000c3cf0f3cfc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00fcfef3c80fe33f83fe
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 18150085487
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffffbc030ffbcf203f8ffe30c8031c0c8cfc0000c3cf3f0cf2
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 20710085487
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffffbc030ffbcf203f8ffe30c8031c0c8cfc0000c3cf3f0cf2
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 23270085487
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c703230c8cfc0000c3cf0f3cfc
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fe03f8cfef3f8ffe
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 24550085487
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8031c0c8c32f3f0ffc0000c3c33f3ffc
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00c3c30ff8ffefffbc3f
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 486149487
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef00c3f230c80f200f800d3034c3c0000c0000c4032
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 486229487
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80fe00c400030f0c3d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 550117487
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e03fb00300c4c0d0003c0030f0c32
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 550149487
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330f80fe0fc8c3203c803e30340310037c000000c0030f0032
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 550229487
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c8c3e03f80310003c0030f0c3d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 4454085487
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303cffe03f83fefff8cf2c0c8c32f3f000030f0cfc00c7cf2
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 8294085487
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f00c4c32000003c30f00fe
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 21094085487
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c0310000c3c03f0c32
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 742149487
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034c3c0000c00f000031
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e03f803e30c80f20fc8c3e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 742229487
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330c80fe33f803130f4c3c0003c00f0f3c3d
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 4902085487
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc330ffbcf203f8ffe30c8031c0c8cfc0000c3cf3f0cf2
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 12582085487
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cc0fe0ffbc3330c80310cc4c3c00000c033f0cf2
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 25382085487
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc833130c8cf233f0ffc00003c030f0031
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ffbc330fcccff
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 1126133487
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd00c4ccd0f3433c000030030f0f3c
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff333cc80fef0cccf3
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 1126141487
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf3203fbf333f3430d3334f3c0000c3c00c4c32
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 1126149487
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830d3334fcd30f0f3c0000cc03f00031
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc33e3cc80f20fc80fe
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 8934085487
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe00c4c323cc833c000030030f0f3c
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff3fccccf3f3cfff3
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 21734085487
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0fef0cc0310000c3c0ff0c32
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 20518197547
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3ff3ffc00c4cfcf3f3c3c0000c3c03f03fc
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fccfe3ff8c320ff4ffd03f8c3f
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 16678157587
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f803f00c4c0d0003c0030f0c32
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 16678237587
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e03f80310003c0030f0c3d
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 18150085587
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0ff8c3233cbcf2f3f00310000c3c33f3032
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc0330fccff
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 18342085587
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c3c00c40fe
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 18982085587
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3330c80fef3f000030f0cfc00c4c3f
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 21798117587
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc3203f8cfe00c43f10000c3cf0f03cd
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21798133587
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fcf3cfcfff3c3c000030030f0f3c
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff80ff33fc0fe0f34c323cc8cfe
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 21798197587
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc3203f8cfe00c43f10000c3cf0f03fd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 21798213587
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc4ffcfff0031f0f0cfc00003c030f3cfc
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffe03fccff03f8cfe30c8cf23fc83fe
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 24550085587
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f0c32
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 25190085587
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcccfe3ff80ff30cbffc00c7c3c0000c3cf3f00fe
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 25446085587
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f333f8ffe03fcc3200c43f1f3f000030f3c3cfff00fe
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 553317207
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3fb003303400000c4c32
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 8297317207
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc32000003130340fe
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21097317207
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc8cf23c34ccd30c83313034cc000000c000c430d
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f030f0c300fc303cc0f0030ff8003300cf03
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 2473317207
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03c3fe03fb0fecff8ccd30cb03100000313034cf2
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 8937317207
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33cc8f0d30c8031000030030340fe
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21737317207
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c8c0d0c34ccd3f000310000cc00f00331
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3f3c0ff0ffc0cc0f33fc80fe0ff8cf3
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 21801357207
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16ed935f26efbb64d7c90016000209405b80007c1bbee0001f0400002152812dd60002074000364d28100000000400000000228100015934a05f75800081d
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2821595d2dde0856574002d64d95d2ddf5936575f77d64d95d000ad936574b77b64d95dbbef5935f2405b82157c9bbee0855f25f77b64d95d
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24652339145) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16e001d6faefb80075be000b0acaed8b77c2b2bb67ddf0acaed8002c9b2bb62ddf26caed8002800048a2dde0000e09f77800038200000025659f77c9b2bb6
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bc2b26bfbbef0ac9afeefb8010aaf016f26c9afeefbc9b26bf00010ac9a5c0000010aaf2dde0042f59f778010bd6000126c9a5c05b8010aaf
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671157206) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162384001373) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x85615949b200215935b268000), (unpackWindows 6 3 5 0x2efb80b77dde5bbc0028000), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24652339145) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671157206) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162384001373) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 1513397207
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbc3d33f7cfd30c7c31000300000c4c3d
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefffbc0333fbcfe33cbcf203f83fe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 14313397207
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f4c3d0003c0000c7c3d
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fe33cbcf203f8ffe
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 425397367
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f40310000c0cf030c31
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbc3ef0c803e30f80fe
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 425397567
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80fe00c400030f0c3d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 1065397327
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf3203fbf333cf403130f4ccc000030c3f30c32
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 1065397367
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f40310000cccf333c31
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303f8cfef3f8f3ef0cbc3e0cfbf3e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 14121413487
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 233413587
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400003f0c3d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 14121437427
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 18665437207
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d30c80310003c0030f40fe
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 22185437207
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4f3dfcf7cfd0fc4c3d000030000c7c3d
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0c0ff33fccfe30c8f3203f8ffe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 22825437207
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff43f130f403100003c00cc7c3d
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff33f83fe33c8ff203f8ffe
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 3951685207
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cb03e30cbc3233c8c31f0c40310003000c0c7032
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300cc0ff03f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 4015685207
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccfcffb0fe0ff8c03c0f8c3233cb0310000031c0c80fe
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 4271685287
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cb03ef0cb03230c8cf230c4031c0c400c0003000c033c31
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f000cc03f03f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 4271685347
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c0fbc32c0c8c3233cb03130c700c000000c00c7c31
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300cc0ff03f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 4271685387
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cfcc00c300f0000c00fe00ff830030c3c8c0320c0c8c00c00000000c000c4c03e
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 4271685587
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc80c31300c8303200cf0c33c000000300300f00031
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f8c33e003f8c0fe0cfcb33f20c3cb30f2333c8c03e
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc333ffb300300ff8c3fe03ff830c3
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cf0f33f3ccf0cf3c30cfcc03c330fccc3f30cf
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 4335733207
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c30cf00ff8c03e003fb30030c0c8c00d300c800310000030000003430f2
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 4335813207
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0320c0c8c03d00cf4c33d0f30000310000030c0033000331
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f30c3cf30c300f003f803fe0f3c8c03e30cfb3003
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 4591693207
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf230cbc0dc0cbc32f0c703130c7c00000300000c4c0d
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffff8c33f03c3fecff8cfe03fb0fef3f8ffe
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 4591701207
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33303c3fe03fb0fecff8cf2c0c8c32c0c4000f000031303703e
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 4591709207
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33303c3fe03fb0fecff8cf2c0c8c32c0c4000f000031303703e
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 4591717207
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb00d303703200c70310000c00f00000d
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f03330ccc0f0ffb3fec0f80fec3f8033
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 4591741207
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf2c0c8c0df034c320034c31f0c40310003c00c0c700d
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fffe30cfc0fcffbcfe0ffb0fec0f80fe33f8ffe
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 4591749207
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb03230cb0310003c0000c4c0d
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc33303c3fec0f80fec3fb3fe
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 4591757207
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f230c80f2c3c8c0d00c80310003c00c0c7032
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf003f00f303c3fecff80fe3fcb03ec3f8c33
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 4591773207
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33303c3fe03fb0fecff8cf2c0c8c32c0c4000f00003130f703e
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4591781207
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c0fbc32c0c8c3233cbc3130f40310003c00c0c7c3d
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30ccc0ff03f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 4591789207
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cb03e30cbc3233c8c3df0f40310003c00c0c7032
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30ccc0ff03f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 4591797207
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2c0fb03230c8cf2c0c4c3d0003c0000c7c3d
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33303cccf3ffbffec3f83fecff8c33
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 4591821207
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcfc4ff1ffc70310003c0000c43f1
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80fe33cbcf2c0fb0fe
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c33303cccf
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 4591829207
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33303c3fe03fb0fecff8cf2c0c8c32c0c4000f00003130f703e
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 4591837207
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec0c8c3233cb0310003c0000c4c3d
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303c0cfc33f3fe03fb0fe0ff8c33
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 4655685207
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e03fbc3233cbcf2f0c70320000031c0c4c32
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0fcff8ffe33fbcfe0ffbffe
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 4911685347
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf23cc7f31c0cb0310cc70cc00000cc00c7331
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe30ccc0f0ffb3fec0f80fec3f8ffe
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 4911685387
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f8c33e0c3c8c0320c0c83cf2000c4c3cc33f30c0cc000000cc0033300331
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33f3ff3cf3cf33f30c03c33330fccf3033003f803fe00ccf30f3
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 4911685547
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cb0323fc7ff130cb0310fc70fc00000fc00c73f1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffff8c33f03c3fecff8cfe03fb0fef3f8ffe
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 4911685587
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8003103cc40ffc000000fc0303f0cffc
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff800fe303f83ff20c3cb30f20cfc8c03e
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c371tll c371tlr
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3f3ff303fcc3ff30cfcc0ffe33ffb3033ccfcc300f
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 4975733207
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd3333400310000033000fc000c0d
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c8cf320c3c83c32300c83032330c8c332
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf3033cf0cc00fe330f8c33e33cf803fe
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 4975813207
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0320c0c80f3d303f4cffd0ff000031000000cc00cf000331
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f33f3cffcc300f003f803fe0f3c8c03e33cfb3033
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 5551733207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec00c00d0000c0000c4c32
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 5551749207
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003303c0f20fc80fe00340320000c0000c4c32
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 5551757207
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003c00c00d0000c0000c4c32
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 5551837207
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0fcc0c0fec00c0c330c803100f43000000c003c00f32
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 5871709207
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc80fe0fc80f2c3cb3f200c800dc0340310000c00c0c4c32
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c00fc03c0330ffb3fec0ccc0f
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 5871733207
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c3032003f8c033000c4000d000003000cc000c00d
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 5871749207
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f2c3c8c3203c8cf200c800dc0340310000c00c0c7032
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfc03f033003f3fec3f83fe00ccc0f
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 5871821207
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe00cccfef3f8ffef0f80fefff4c3230fb0fe
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cfff3f0cff33c3cf303fc0ff0cc00fc03c0cf
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 5871829207
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc80fe0fcb0f233cb3f230c803dc0f40310000c00c0c40f2
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c00fc03c0330ffb3fec0ccc0f
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 6191733207
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc3cf033cccf3f33cc830d30c8fc00000cc000c40fe
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 6191749207
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803230c80310000cc03f0030d
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303f3330fc80fec0cf0f3
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part064
