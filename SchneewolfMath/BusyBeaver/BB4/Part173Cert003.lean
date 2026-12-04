import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def c280M : Machine 4 := unpackMachine4 15195901217
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c40331fcfc3fff0000c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cd3c3343ccd3f3343f0d00334330d03034030d03c3430cd
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03830330f3c8000e0c03833320fcc830323ff3400320f0c830f2
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfcff3f3ffccf03f3f0fcf0f33f3ccf3330f0ccfc333fcccf3f3
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 7772645257
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80f10fc40320c3003100c03300030331
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfce030c0cf0c38f0e3fc800e3038cce
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 10332645257
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc83f100c8c3200c433100c000c0c300f1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfce030c0cf0c38f0e3fc800e3038cce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 11612645257
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f3203c43f100c830c00c43f000c00f00030331
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cfce0c0c0c30c38f0e3fc800e3038cce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 20572645257
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80f10fc40320c3003100c03f00030331
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce030c0ff0c38f0e3fc800e3038cce
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 21852645257
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83f100c8c3200c433100c000c0c300f1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce030c0ff0c38f0e3fc800e3038cce
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 92693437
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c3803203343cd003833c3fc003c3cc003030c033033c00f1
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 92709437
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c383320f3403200380f100f033c33c003030c0f303fc00cd
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 92717437
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ff000f033c03c0cf000c0c303cc03f0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccce3f38303303830e0f340320038f0e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 92773437
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403c0cf00f133c03f000c0c303cc0ff0
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c38cce3f38c0e0ff4032003830e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 92781437
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100f033c03c4cf000c0c303cc0ff0
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c38cce3f38c0e0ff4032003830e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 92789437
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 7772645457
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc0ef0c800ef0380f133c433c00c003c30c4032
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 10332645457
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf23fc4032f0c8f3103c433c00c003c30c4cf1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcceff380c30c38f0e0038c0ef03bf0e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 11612645457
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803233c4ff1f0c8c313cc403c00c03300cf00f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf000c0c30c3ff0ef33bc0e0038c0e3c3bfce
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 23132645457
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf323fc4032f0c8f3103c433c00c003c30c4cf1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f3bfce030cf0efc38c0effc800ef03bcce
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 92645497
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00e303bc0e03c4cf100c303000f0032
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 156733237
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e030c00e03f403230380f133c4c3000c3030303003d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 14364693217
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcc0e00c800e3c380cd3fc00f13cc003030c033033c03cd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 14364709217
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcc0e0cc800e3c383cd03c40cd33c003030c0f303fc0032
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 14364717217
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e0c0c0c3033403200c0c3003c400e
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 14364773217
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f380c300fcf0e0038c0e0c38cce
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 14364781217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f103f4cf000c0c303cc0ff0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f380c300fcf0e0038c0e0c38cce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 1756645497
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303c3cff03800e30380c300c80f133c40fc00c30300cc4cf2
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 14556645237
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c40331003c4c0f130030300c000c30030300c030cc
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf00e0030c00ff30038300e0c0c830f20003b300e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 14556645477
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30ffc00e303bc0e03c403200c0cfc0cc4cf2
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 732645237
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e03c4cf100c30303030032
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 10972645257
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc733103c70f13c33f0c00c0c0cf033031
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23ccbf3233c8332c0c8c32f0cb332
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3c3bf0e333830ec038c0ef03b30e
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf333fccf0f3c0cfc3cccf3f3cf0cf
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 22492645257
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c33133cc4c031000c0300c0f030cc31
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb3f32cc3cb3c320ffc40032cc0cb3332
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c308tll c308tlr
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcccff30ffc00f33cf38ffce303fcf0ce0cc383f0e0303b3ff200038300e0f038fcce
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 732669297
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0cdf033400323c033f00c000c330300c03000f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3003cc30f33c3ccc0330003b000e0c03bc033
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 732693297
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c43c0c003c73ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc33333cccc0330cc383f0e330cc0c0e00038300e33f340ccd33334c3cd000c83c0e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 732773297
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c0fd0f0333ff00c03000f103fc033f0ccfc33c30000c33030cfcc03ff0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccc00f3300cc33ce0ff38cc330f038000e0c038003203ff4cffd030c80f0e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 732781297
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4c0fd333f433f10c0303c0c003c43ff1
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c312tll c312tlr
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc33333cccc0333cf38ffce330ccf0ce0cc383f0e03038003200038300e0f038fcce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 732693437
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30038c0e3c38fcd03c4ccd0f34032
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 732709437
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc30e3c3800e3f3403230380f130f0f3cf3c0030f0c3f30ffc0ccd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 732749437
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e03c4cfd00c3c3030f0032
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 732773437
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc00e303bcfd03c4cfd00c8ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 732781437
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3c03c43f1f3c3ff000c3c30fcc0c3c
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c38cce3f38c0e3ff4032003830e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 732789437
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0e0f3800e3ff40320cc8c0e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 8412645457
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4f3c00c0c3c0cf3f3c
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0f3333cc0e00cbc32003bc0e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 10972645457
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc32ffc4032fccbf3103c4f3c00c0c3cf0c7cf1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf03ccccff33ff0ef33830e303bc0e3c3bfce
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23772645457
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff20cc8032f0cbf32f3c7f3103c4f3c00c0c3cf0c7ff1
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fffce03cfcff0f3bf0ef33830e303bc0e3c38fce
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 8412645477
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8032f0cbf320cf0f3c00c033030f00f1
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3cc0e3fcbff20038f0e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 21212645477
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc83fc00c0c3c3cf00f1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f380f333fcf0e0038c0e0c38cce
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 732693497
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c3c3030f033c
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333ccc0ef334032003bc33
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 732709497
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c334fccd0f0f3fff00c0f000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccfc330fc38f0333cccc0c0e0f038000e3ff3400320c038330e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 732749497
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30038c0ef038cfdf3f4c3c00c3c3003c4032
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 732781497
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff40ffd3c3f400f103fc4fcfd0c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccf0330cf383fce3f0cc300e0f0380c323fff40032000380f0e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 732789497
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3f4fffd0f0f000f13c3f7f3f0fffc3fc30000c3f030ffcc0303c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33003cc3fce3c0ccfc330f0380f0e030c8000e0c03833ce
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 796653217
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e33c4c0d00c303003c4032
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 8476661217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33033c000e000cb30320c038300d00c34c031000c03330003c40ccd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21276661217
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc400f1033c40f3100cc4c33133cc40c31000c4c03103fc0003000fc033f00ffc0cc31
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0c80c320f0c8303203f340032cc0c80ccd03c3400cd0f034000d0c0340c0d00c3403cd
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc380c0e0f038000e0ffcb3ff20c03833f20f3cb3cf20c3cb33320fccb3f32cc3cb33f2
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff333fcc0ff033fc03ff003cc33ce0ff3830ce03c383f0e0f33800ff
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 14876717217
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300ffc0e0038c0e0cccc0d03340f100c0c3033c4032
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 796733237
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3303bc0e00c8cfdf3f400ef3c40f133c7c3000c3030f030c3d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 796733337
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f333f4032003bc0c03c400c00c3c303030c3d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 796733377
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320038c0e03c4c3d00c3c30f030cfd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 796733537
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03ccf0e303830e3338ffd00c8f3d0fc4c3d33f400e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 796733577
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0e3338fce0038c0e33f4ffd00c830e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 796773397
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc00e303bc0e33c4c3d00c00cc03c4032
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 796773437
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc00e303bcfd03c4c3d33f4032
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2204645217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0ef0380f333c403200c303003c400e
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 3484693217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03cc0cf3c038000e0c03800f3000c830f1c0034c031000c0c030003c73032
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 3484773217
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10cfc4cc3130cc4cf3130fc0cff0000c0c0f0333c0c031
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33032cf0cb03fdc3ff40032c3cf700fdc00f70c3dc0cf70cfd
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e0fc38300e030383c0eccfcb3ff2cfccb30f2cf3c8000e
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf003cc300f3f338f3ce3ff383c0f
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 8604645457
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccff03800e30380f300c80f133c433c00c003c30c7c32
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 15004709217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc30e0038c0e3c38fcd03c4ccdf3c0030f0c3f30ffc0032
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 15004749217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0ef0380f333f403200c3c3003c400e
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15004781217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43f133f43fdf3c3ff000c3c30fcc00f1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f380f330fcf0e0038c0e0c38cce
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 15004789217
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f7cf000c3c30fcc3ff0
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcf0e0cc800e30383ce
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 21404645397
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc380320038c0e33300f100c00f003303f1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf3333833303ccc3f
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part173
